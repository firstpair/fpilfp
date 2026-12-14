#!/usr/bin/env python3
# /// script
# requires-python = ">=3.10"
# dependencies = ["beautifulsoup4", "lxml"]
# ///
"""Download the published Functional Programming in Lean and build an EPUB 3.
Requires: python3 -m pip install beautifulsoup4 lxml   (or: uv run fpil_to_epub_v3.py)
Usage: python3 fpil_to_epub_v3.py [output.epub] [--cache DIR] [--no-fonts]
Optional --base URL permits testing or using a local HTTP mirror.

Version 3 reproduces the look of the online edition instead of restyling it:
  * the site's own stylesheets (book.css, verso-vars.css, theme.css and the
    per-page <style> blocks) are bundled, and its web fonts are embedded;
  * hover tooltips, which the site keeps hidden until the pointer is over the
    code, are removed (v2 left them in, so every `#eval` had its result glued
    in front of it), as are collapsed proof states and collapsed message cases;
  * error, warning and information output keep their coloured bars and the
    wavy underline on the offending code;
  * text the site draws with CSS ::before/::after, which many EPUB readers
    drop, is written into the document: the arrows between evaluation steps,
    the ={ ... }= reasons of equational steps, `$ ` shell prompts and `case`
    labels of goals;
  * CSS custom properties are resolved to plain values, because Kindle's
    converter and older readers ignore var();
  * TeX mathematics, rendered by KaTeX in the browser, becomes MathML when
    pandoc is installed.
"""
import argparse, hashlib, mimetypes, os, re, shutil, subprocess, sys, uuid, zipfile
from datetime import datetime, timezone
from html import escape
from urllib.parse import urljoin, urlsplit, urlunsplit, unquote
from urllib.request import Request, urlopen
from bs4 import BeautifulSoup, Comment
from lxml import etree

BASE='https://lean-lang.org/functional_programming_in_lean/'
TITLE='Functional Programming in Lean'
AUTHOR='David Thrane Christiansen'
LICENSE='https://creativecommons.org/licenses/by/4.0/'
# Current published chapter paths, in the author's reading order.
MAIN_SECTIONS = (
    'Introduction', 'Acknowledgments', 'Getting-to-Know-Lean',
    'Hello___-World___', 'Interlude___-Propositions___-Proofs___-and-Indexing',
    'Overloading-and-Type-Classes', 'Monads',
    'Functors___-Applicative-Functors___-and-Monads', 'Monad-Transformers',
    'Programming-with-Dependent-Types', 'Interlude___-Tactics___-Induction___-and-Proofs',
    'Programming___-Proving___-and-Performance', 'Next-Steps',
)
# Appended after the site's own CSS: undo the web-application layout, keep the reading styles.
OVERRIDES='''
html { font-size: 100%; }
body { margin: 0; padding: 0; font-family: var(--verso-text-font-family); color: var(--verso-text-color, black); }
main { container: none; display: block; }
.content-wrapper { padding: 0 4%; margin: 0; max-width: none; }
main section { max-width: none; }
pre, code { overflow-y: visible; }
.hl.lean.block, pre { white-space: pre-wrap; overflow-wrap: break-word; }
img, svg { max-width: 100%; height: auto; }
nav#toc ol { list-style: none; padding-left: 1em; } nav#toc li { margin: .45em 0; }
/* The site passes each severity's underline colour down through a custom property set on the element. */
.hl.lean .has-info.error, .hl.lean .has-info.error * { text-decoration-color: #ff0000; }
.hl.lean .has-info.warning, .hl.lean .has-info.warning * { text-decoration-color: #e7a71d; }
.hl.lean .has-info.information, .hl.lean .has-info.information * { text-decoration-color: #4777ff; }
/* Literal stand-ins for the site's ::before/::after text. */
.eval-steps .eval-arrow { display: block; margin-left: 1em; font-size: 175%; }
.eq-steps .reason > .eq-open, .eq-steps .reason > .eq-close { font-family: var(--verso-code-font-family); font-style: normal; font-weight: 600; align-self: center; }
.eq-steps .reason > .eq-open { margin-right: 0.5em; } .eq-steps .reason > .eq-close { margin-left: 1em; }
.command > .prompt-lit { font-weight: 600; }
.example-file > * > .lineno { display: inline-block; border-right: 1px solid #ddd; width: 2em; padding-right: 0.25em; margin-right: 0.25em; text-align: right; font-style: normal; }
.hl.lean .goal-name > .case-lit { font-style: normal; }
.hl.lean .case-label > .case-tri { font-size: 70%; }
.hl.lean .labeled-case > :not(:first-child) { max-height: none; overflow: visible; }
'''
FONT_CSS=('static/fonts/source-sans/source-sans-3.css','static/fonts/source-code-pro/source-code-pro.css',
          'static/fonts/noto-sans-mono/noto-sans-mono.css')
FONT_WEIGHTS={'400','600','700','100 900'}   # the weights the book's pages actually use
SITE_CSS=('verso-vars.css','book.css','static/theme.css')
CACHE=None

def fetch(url):
    if CACHE:
        key=os.path.join(CACHE,hashlib.sha256(url.encode()).hexdigest())
        if os.path.exists(key):
            with open(key,'rb') as f: data=f.read()
            with open(key+'.type') as f: return data,f.read()
        data,mime=fetch_live(url)
        os.makedirs(CACHE,exist_ok=True)
        with open(key,'wb') as f: f.write(data)
        with open(key+'.type','w') as f: f.write(mime)
        return data,mime
    return fetch_live(url)

def fetch_live(url):
    error=None
    for attempt in range(3):
        try:
            with urlopen(Request(url, headers={'User-Agent':'FPIL-EPUB-Converter/3.0'}), timeout=45) as r:
                return r.read(), r.headers.get_content_type()
        except Exception as e: error=e
    raise RuntimeError(f'Cannot download {url}: {error}')

def canonical(url):
    p=urlsplit(url); path=p.path
    if path.endswith('/index.html'): path=path[:-10]
    elif not path.endswith('/') and '.' not in path.rsplit('/',1)[-1]: path+='/'
    return urlunsplit((p.scheme,p.netloc,path,'',''))

# BeautifulSoup collapses whitespace-only strings outside <pre>, which destroys
# the indentation of Verso's <code class="hl lean block"> listings. Keeping the
# root element in the preserve set keeps every string exactly as served.
KEEP_WS={'preserve_whitespace_tags':{'html','pre','textarea'}}
def soup_for(url): return BeautifulSoup(fetch(url)[0], 'lxml', **KEEP_WS)

def inner(soup,url):
    hs=soup.find_all('h1')
    if not hs: raise RuntimeError('No page heading: '+url)
    h=hs[-1]
    for x in reversed(hs):
        if x.find_parent(['main','article']): h=x; break
    content=h.find_parent('article') or h.find_parent('main')
    if not content:
        content=h.parent
        while content.parent and not content.find(['p','ol','ul','section','pre']): content=content.parent
        if content.name=='body': raise RuntimeError('Unable to isolate content: '+url)
    return content,h

def title_of(h):
    return re.sub(r'\s+',' ',h.get_text(' ',strip=True).replace('🔗','')).strip()

def xhtml(title,body,nav=False):
    data=('<?xml version="1.0" encoding="UTF-8"?>\n'
        '<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" xml:lang="en" lang="en">'
        f'<head><title>{escape(title)}</title><link rel="stylesheet" type="text/css" href="style.css"/></head><body>{body}</body></html>')
    etree.fromstring(data.encode())
    return data.encode()

def strip_dynamic_css(css):
    """Drop rules that cannot work in a book: generated text (written into the
    document instead), hover-only rules, tooltips, and the site chrome."""
    css=re.sub(r'/\*.*?\*/','',css,flags=re.S)
    out=[]; i=0; n=len(css)
    while i<n:
        j=css.find('{',i)
        if j<0: break
        depth=1; k=j+1; quote=None
        while k<n and depth:
            ch=css[k]
            if quote:                       # braces inside strings, e.g. content: "={"
                if ch=='\\': k+=1
                elif ch==quote: quote=None
            elif ch in '"\'': quote=ch
            else: depth+=(ch=='{')-(ch=='}')
            k+=1
        sel=css[i:j].strip(); block=css[j:k]
        i=k
        if sel.startswith('@media') and 'hover' in sel: continue
        if sel.startswith(('@media','@container','@supports')):
            inner=strip_dynamic_css(block[1:-1])
            if inner.strip() and not sel.startswith('@container'): out.append(sel+'{'+inner+'}')
            continue
        if sel.startswith('@font-face'): continue
        if not sel.startswith(':root'):
            sel=re.sub(r':not\(\.tactic-state(?: \*)?\)','',sel)   # proof states are removed from the document
            parts=[p.strip() for p in sel.split(',')]
            parts=[p for p in parts if not re.search(r':{1,2}(before|after)\b|:hover|\.tippy|#toc|#toggle|#logo|#meta|\bheader\b|\.header-|\.prev-next|\.toc-|search|\.hover-info|\.hover-container|\.tactic|input\[',p)]
            if not parts: continue
            sel=', '.join(parts)
        out.append(sel+' '+block)
    return '\n'.join(out)

def resolve_vars(css):
    """Replace CSS custom properties by their values. Kindle's converter and
    older reading systems ignore var(), which silently drops every colour and
    font the site defines that way."""
    table={}
    for name,value in re.findall(r'(--[\w-]+)\s*:\s*([^;{}]+);',css): table[name]=value.strip()
    def expand(text,depth=0):
        out=[]; i=0
        while True:
            j=text.find('var(',i)
            if j<0: out.append(text[i:]); break
            out.append(text[i:j]); k=j+4; level=1
            while k<len(text) and level:
                level+=(text[k]=='(')-(text[k]==')'); k+=1
            name,_,fallback=text[j+4:k-1].partition(',')
            value=table.get(name.strip())
            if value is None or depth>8: value=fallback.strip()
            out.append(expand(value,depth+1) if 'var(' in value else value); i=k
        return ''.join(out)
    css=expand(css)
    css=re.sub(r'(?<=[{;\s])--[\w-]+\s*:[^;{}]*;','',css)            # the definitions themselves
    css=re.sub(r'(?<=[{;\s])[\w-]+\s*:\s*(!important)?\s*;','',css)   # declarations left without a value
    return css

def tex_to_mathml(sources):
    """Render TeX with pandoc, as KaTeX does in the browser. Returns {tex: mathml}."""
    if not sources or not shutil.which('pandoc'): return {}
    done={}
    for tex,display in sources:
        d='$$' if display else '$'
        try:
            r=subprocess.run(['pandoc','-f','markdown','-t','html','--mathml'],input=d+tex+d,capture_output=True,text=True,timeout=30)
        except Exception: continue
        m=re.search(r'<math.*?</math>',r.stdout,re.S)
        if r.returncode==0 and m: done[(tex,display)]=m.group()
    return done

def run(base,out,fonts=True):
    base=canonical(base); root=urlsplit(base); pages={}; children={}; assets={}; inline_css=[]; mathml={}
    def relative_depth(u): return len(urlsplit(u).path[len(root.path):].strip('/').split('/')) if u!=base else 0
    def resolve(url, href, soup):
        # HTML base elements override the document's own URL. Verso also uses
        # links containing fragments; those identify headings, not other pages.
        tag=soup.find('base',href=True)
        refbase=urljoin(url,tag['href']) if tag else url
        raw=urljoin(refbase,href)
        # Some generators emit book-root-relative paths without a leading slash.
        bookpath=root.path.lstrip('/')
        if bookpath and href.startswith(bookpath):
            raw=urljoin(base,'/'+href)
        return raw
    def visit(url):
        if url in pages: return
        soup=soup_for(url); content,h=inner(soup,url)
        title=title_of(h)
        print(f'{len(pages)+1:3d} {title}',flush=True)
        pages[url]=(soup,content,title); children[url]=[]
        for st in soup.find_all('style'):
            text=st.get_text()
            if text.strip() and text not in inline_css: inline_css.append(text)
        for a in soup.find_all('a',href=True):
            raw=resolve(url,a['href'],soup); p=urlsplit(raw); dest=canonical(raw)
            if p.scheme!=root.scheme or p.netloc!=root.netloc: continue
            if not dest.startswith(url) or dest==url or not dest.endswith('/') or relative_depth(dest)!=relative_depth(url)+1: continue
            if dest in children[url]: continue
            if dest[len(url):].startswith(('-', '.', '_')): continue
            children[url].append(dest)
        if url==base and base==BASE:
            expected=[urljoin(base,x+'/') for x in MAIN_SECTIONS]
            if set(children[url])!=set(expected):
                print(f'  Using verified chapter list (discovered {len(children[url])} links).',flush=True)
            children[url]=expected
        for dest in children[url]: visit(dest)
    visit(base)
    if base==BASE:
        # The first chapter alone has nine separate reading pages; protect
        # against silently producing only chapter introductions.
        first_chapter=urljoin(base,'Getting-to-Know-Lean/')
        if len(children[first_chapter])<9 or len(pages)<40:
            raise RuntimeError(f'Only {len(pages)} reading pages discovered, including {len(children[first_chapter])} first-chapter subsections. Refusing incomplete EPUB. Please report this output.')
    names={url:f'p{i:03d}.xhtml' for i,url in enumerate(pages)}
    # Preserve all heading anchors in the original content and convert page links.
    def add_asset(url):
        if url not in assets:
            data, mime=fetch(url)
            if mime=='application/octet-stream': mime=mimetypes.guess_type(urlsplit(url).path)[0] or mime
            ext=mimetypes.guess_extension(mime) or '.bin'
            if mime=='image/jpeg': ext='.jpg'
            if not mime.startswith('image/'): raise RuntimeError('Unsupported image: '+url+' ('+mime+')')
            name='assets/'+hashlib.sha256(url.encode()).hexdigest()[:18]+ext
            assets[url]=(name,data,mime)
        return assets[url][0]
    def clean(url,content):
        # Copy only the reading pane, not the web application's sidebar or scripts.
        c=BeautifulSoup(str(content),'lxml',**KEEP_WS).body.find(recursive=False)
        for x in c.find_all(string=lambda t:isinstance(t,Comment)): x.extract()
        doc=BeautifulSoup('','lxml')
        def lit(cls,text,name='span'):
            t=doc.new_tag(name); t['class']=cls; t.string=text; return t
        # 1. Tooltips and proof states are invisible on the site until hovered or toggled.
        for t in c.select('.hover-container, .hover-info, .tactic-state, input.tactic-toggle'):
            if t.parent: t.decompose()
        # 2. Collapsible cases inside messages: keep what the site shows on load.
        for box in c.select('.case-label input[type="checkbox"]'):
            label=box.find_parent(class_='case-label'); case=label.find_parent(class_='labeled-case') if label else None
            if case and not box.has_attr('checked'):
                for sib in list(label.find_next_siblings()): sib.decompose()
            if label: label.insert(0,lit('case-tri','\u25bc ' if box.has_attr('checked') else '\u25b6 '))
        # 3. Text the site generates in CSS.
        for steps in c.select('.eval-steps'):
            blocks=[x for x in steps.find_all(recursive=False)]
            for b in blocks[:-1]: b.append(lit('eval-arrow','\u27f9'))
        for r in c.select('.eq-steps .reason'):
            r.insert(0,lit('eq-open','={')); r.append(lit('eq-close','}='))
        for cmd in c.select('.shell-commands .command, .shell-command.inline .command, .interaction .command'):
            cmd.insert(0,lit('prompt-lit','$ '))
        for g in c.select('.hl.lean .goal-name'): g.insert(0,lit('case-lit','case '))
        for f in c.select('.example-file'):
            number=0
            for line in f.find_all(class_=['line','empty'],recursive=False):
                numbered='line' in line.get('class',[]); number+=numbered
                line.insert(0,lit('lineno',str(number) if numbered else ''))
        authors=c.select('.authors .author')
        for i,a in enumerate(authors[:-1]): a.insert_after(' and ' if i==len(authors)-2 else ', ')
        # 4. Mathematics: the site ships TeX and renders it with KaTeX in the browser.
        for m in c.select('.math'):
            key=(m.get_text(),'display' in m.get('class',[]))
            if key in mathml:
                m.clear(); m.append(BeautifulSoup(mathml[key],'html.parser'))
        for t in c.select('script, style, nav, button, input, form, template, noscript, iframe, [role="navigation"], [hidden], [aria-hidden="true"]'):
            if t.parent: t.decompose()
        for a in c.find_all('a',href=True):
            if a.get_text(strip=True)=='🔗': a.decompose(); continue
            target=resolve(url,a['href'],pages[url][0]); p=urlsplit(target); dest=canonical(target)
            if dest in names: a['href']=names[dest]+('#'+p.fragment if p.fragment else '')
            elif p.scheme in ('https','http','mailto'): a['href']=target
            else: a.attrs.pop('href',None)
        for img in c.find_all('img'):
            src=img.get('src') or img.get('data-src')
            if not src: raise RuntimeError('Image without source on '+url)
            if not src.startswith('data:'): img['src']=add_asset(resolve(url,src,pages[url][0]))
            img.attrs.pop('srcset',None); img.attrs.pop('loading',None)
            if not img.has_attr('alt'): img['alt']=''
        for t in c.find_all(True):
            for attr in list(t.attrs):
                if attr.startswith('on') or attr.startswith('data-') or attr in ('contenteditable','tabindex','autofocus','popover','popovertarget'):
                    del t.attrs[attr]
        # lxml's HTML parser normalizes HTML-only entities, then writes XML-safe markup.
        from lxml import html as lh
        fragment=lh.fragment_fromstring(c.decode_contents(formatter='minimal'),create_parent='div')
        for elem in fragment.iter():
            if elem.tag in ('svg','math'):
                elem.set('xmlns','http://www.w3.org/2000/svg' if elem.tag=='svg' else 'http://www.w3.org/1998/Math/MathML')
            for attr in list(elem.attrib):
                if ':' in attr and not attr.startswith('xml:'): del elem.attrib[attr]
        return '<main>'+etree.tostring(fragment,method='xml',encoding='unicode')+'</main>'
    mathml.update(tex_to_mathml({(m.get_text(),'display' in m.get('class',[])) for _,content,_ in pages.values() for m in content.select('.math')}))
    files={}; properties={}; font_files={}
    css=[]
    for name in SITE_CSS:
        try: css.append(strip_dynamic_css(fetch(urljoin(base,name))[0].decode('utf-8')))
        except Exception as e: print(f'  Stylesheet {name} unavailable ({e}); continuing.',flush=True)
    css+= [strip_dynamic_css(x) for x in inline_css if not x.strip().startswith('/static/')]
    faces=[]
    if fonts:
        for sheet in FONT_CSS:
            sheet_url=urljoin(base,sheet)
            try: text=fetch(sheet_url)[0].decode('utf-8')
            except Exception as e: print(f'  Font sheet {sheet} unavailable ({e}); continuing.',flush=True); continue
            for face in re.findall(r'@font-face\s*\{(.*?)\}',text,re.S):
                weight=re.search(r'font-weight:\s*([^;]+);',face); family=re.search(r"font-family:\s*([^;]+);",face); style=re.search(r'font-style:\s*([^;]+);',face)
                srcs=re.findall(r"url\(['\"]?([^'\")]+)['\"]?\)\s*format\(['\"]([^'\"]+)['\"]\)",face)
                if not (weight and family and srcs) or weight.group(1).strip() not in FONT_WEIGHTS: continue
                src=next((u for u,f in srcs if f=='woff2'),None) or next((u for u,f in srcs if f=='truetype'),None)
                if not src: continue
                font_url=urljoin(sheet_url,src)
                if font_url not in font_files:
                    try: data=fetch(font_url)[0]
                    except Exception as e: print(f'  Font {src} unavailable ({e}); continuing.',flush=True); continue
                    ext='.woff2' if src.endswith('woff2') else '.ttf'
                    font_files[font_url]=('fonts/'+hashlib.sha256(font_url.encode()).hexdigest()[:16]+ext,data,'font/woff2' if ext=='.woff2' else 'font/ttf')
                faces.append(f"@font-face {{ font-family: {family.group(1).strip()}; font-weight: {weight.group(1).strip()}; font-style: {style.group(1).strip() if style else 'normal'}; src: url('{font_files[font_url][0]}'); }}")
    stylesheet='\n'.join(faces)+'\n'+resolve_vars('\n'.join(css+[OVERRIDES]))
    version=re.search(r'\b4\.\d+\.\d+\b',pages[base][1].get_text(' ',strip=True))
    version=version.group() if version else 'published online edition'
    for url,(_,content,title) in pages.items():
        body=clean(url,content)
        if url==base:
            body+=f'<section><h2>About this EPUB</h2><p>Unofficial format conversion of the online edition, Lean {escape(version)}. Text by {AUTHOR}. Copyright Microsoft Corporation 2023 and Lean FRO, LLC 2023–2026. Licensed under <a href="{LICENSE}">CC BY 4.0</a>. <a href="{escape(base)}">Original online edition</a>; <a href="https://github.com/leanprover/fp-lean">source repository</a>. Changes: offline EPUB layout and navigation; the appearance follows the online edition, without its hover tooltips, expandable proof states and other web-only interactions.</p></section>'
        name=names[url]; files[name]=xhtml(title,body)
        properties[name]=' '.join(p for p,marker in [('svg','<svg'),('mathml','<math')] if marker in body)
    def nav_node(url):
        title=pages[url][2]
        nested=children[url]
        return '<li><a href="'+names[url]+'">'+escape(title)+'</a>'+('<ol>'+''.join(nav_node(x) for x in nested)+'</ol>' if nested else '')+'</li>'
    nav='<nav epub:type="toc" id="toc"><h1>Contents</h1><ol><li><a href="'+names[base]+'">Title page</a></li>'+''.join(nav_node(x) for x in children[base])+'</ol></nav>'
    files['nav.xhtml']=xhtml('Contents',nav); files['style.css']=stylesheet.encode()
    manifest=[]; spine=[]
    for i,(name,data) in enumerate(files.items()):
        media='application/xhtml+xml' if name.endswith('.xhtml') else 'text/css'
        prop='nav' if name=='nav.xhtml' else properties.get(name,'')
        manifest.append(f'<item id="f{i}" href="{name}" media-type="{media}"'+(f' properties="{prop}"' if prop else '')+'/>')
        if name in names.values(): spine.append(f'<itemref idref="f{i}"/>')
    for i,(name,data,mime) in enumerate(list(assets.values())+list(font_files.values())):
        files[name]=data; manifest.append(f'<item id="asset{i}" href="{name}" media-type="{mime}"/>')
    uid='urn:uuid:'+str(uuid.uuid4()); modified=datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    opf=f'''<?xml version="1.0" encoding="UTF-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="uid">{uid}</dc:identifier><dc:title>{TITLE}</dc:title><dc:creator>{AUTHOR}</dc:creator><dc:language>en</dc:language><dc:source>{escape(base)}</dc:source><dc:rights>Creative Commons Attribution 4.0 International; unofficial format conversion</dc:rights><meta property="dcterms:modified">{modified}</meta></metadata><manifest>{''.join(manifest)}</manifest><spine>{''.join(spine)}</spine></package>'''
    etree.fromstring(opf.encode())
    with zipfile.ZipFile(out,'w') as z:
        z.writestr('mimetype','application/epub+zip',compress_type=zipfile.ZIP_STORED)
        z.writestr('META-INF/container.xml','<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="EPUB/content.opf" media-type="application/oebps-package+xml"/></rootfiles></container>')
        z.writestr('EPUB/content.opf',opf,compress_type=zipfile.ZIP_DEFLATED)
        for name,data in files.items(): z.writestr('EPUB/'+name,data,compress_type=zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(out) as z:
        assert z.testzip() is None
        for name in z.namelist():
            if name.endswith(('.xhtml','.opf','.xml')): etree.fromstring(z.read(name))
    print(f'Created {out}: {len(pages)} reading pages, {len(assets)} images, {len(font_files)} fonts, {len(mathml)} formulas; Lean {version}.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('output',nargs='?',default='Functional Programming in Lean.epub'); p.add_argument('--base',default=BASE)
    p.add_argument('--cache',help='directory for downloaded files, reused on the next run'); p.add_argument('--no-fonts',action='store_true',help='do not embed the web fonts')
    args=p.parse_args(); CACHE=args.cache
    try: run(args.base,args.output,fonts=not args.no_fonts)
    except Exception as e: sys.exit(f'Conversion failed: {e}')
