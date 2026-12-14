#!/usr/bin/env python3
# /// script
# requires-python = ">=3.10"
# dependencies = ["beautifulsoup4", "lxml", "pygments"]
# ///
"""Download the published Functional Programming in Lean and build an EPUB 3.
Requires: python3 -m pip install beautifulsoup4 lxml pygments
Usage: python3 fpil_to_epub.py [output.epub]
Optional --base URL permits testing or using a local HTTP mirror.
"""
import argparse, hashlib, mimetypes, re, sys, uuid, zipfile
from datetime import datetime, timezone
from html import escape
from urllib.parse import urljoin, urlsplit, urlunsplit, unquote
from urllib.request import Request, urlopen
from bs4 import BeautifulSoup, Comment
from lxml import etree
from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers import get_lexer_by_name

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
CSS='''body { font-family: serif; line-height: 1.45; margin: 4%; }
h1,h2,h3,h4 { font-family: sans-serif; line-height: 1.2; }
h1 { font-size: 1.7em; } h2 { font-size: 1.35em; }
p { margin: .65em 0; } a { color: #2865a0; }
pre, code, .hl, .lean { font-family: monospace; font-size: .88em; }
pre, code.block, .hl.block, .lean.block, .code-block { display: block; white-space: pre-wrap; overflow-wrap: break-word; background: #f1f4f7; color: #20252b; padding: .65em; border-left: 3px solid #a1b2c5; margin: .7em 0; }
pre code { font-size: 1em; padding: 0; }
code { white-space: pre-wrap; } .keyword,.kw { color: #762ca5; font-weight: bold; }
.const,.constant,.type { color: #20568c; } .string,.str { color: #126c41; } .comment { color: #68757e; font-style: italic; }
img,svg { max-width: 100%; height: auto; } table { border-collapse: collapse; max-width:100%; } td,th { border:1px solid #a0a0a0; padding:.3em; }
blockquote { margin: 1em; border-left: 2px solid #888; padding-left: .8em; }
nav ol { list-style: none; padding-left: 1em; } nav li { margin: .45em 0; }
'''+HtmlFormatter(style='friendly').get_style_defs('.highlight')

def fetch(url):
    error=None
    for attempt in range(3):
        try:
            with urlopen(Request(url, headers={'User-Agent':'FPIL-EPUB-Converter/1.0'}), timeout=45) as r:
                return r.read(), r.headers.get_content_type()
        except Exception as e: error=e
    raise RuntimeError(f'Cannot download {url}: {error}')

def canonical(url):
    p=urlsplit(url); path=p.path
    if path.endswith('/index.html'): path=path[:-10]
    elif not path.endswith('/') and '.' not in path.rsplit('/',1)[-1]: path+='/'
    return urlunsplit((p.scheme,p.netloc,path,'',''))

def soup_for(url): return BeautifulSoup(fetch(url)[0], 'lxml')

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

def run(base,out):
    base=canonical(base); root=urlsplit(base); pages={}; children={}; assets={}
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
        c=BeautifulSoup(str(content),'lxml').body.find(recursive=False)
        for x in c.find_all(string=lambda t:isinstance(t,Comment)): x.extract()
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
        # Syntax highlight code without discarding the original marked-up examples.
        lexer=get_lexer_by_name('lean4'); formatter=HtmlFormatter(nowrap=True)
        for t in c.find_all(['pre','code']):
            classes=t.get('class',[])
            isblock=(t.name=='pre' or 'block' in classes or 'lean' in classes and '\n' in t.get_text())
            if not isblock or t.find_parent('pre') or t.find(['span','a','div']): continue
            if any(x in ' '.join(classes).lower() for x in ('output','error','warning','message')): continue
            raw=t.get_text()
            if not re.search(r'\b(def|theorem|inductive|structure|instance|example|match|let|import|namespace|class|fun)\b|#(eval|check|print|reduce)',raw): continue
            marked=BeautifulSoup(highlight(raw,lexer,formatter),'html.parser')
            t.clear()
            for node in list(marked.contents): t.append(node.extract())
            t['class']=classes+['highlight','block']
        for t in c.find_all(True):
            for attr in list(t.attrs):
                if attr.startswith('on') or attr.startswith('data-') or attr in ('contenteditable','tabindex','autofocus','popover','popovertarget'):
                    del t.attrs[attr]
            if t.name=='details': t.name='div'; t.attrs.pop('open',None)
            if t.name=='summary': t.name='p'
        # lxml's HTML parser normalizes HTML-only entities, then writes XML-safe markup.
        from lxml import html as lh
        fragment=lh.fragment_fromstring(c.decode_contents(formatter='minimal'),create_parent='div')
        for elem in fragment.iter():
            if elem.tag in ('svg','math'):
                elem.set('xmlns','http://www.w3.org/2000/svg' if elem.tag=='svg' else 'http://www.w3.org/1998/Math/MathML')
            for attr in list(elem.attrib):
                if ':' in attr and not attr.startswith('xml:'): del elem.attrib[attr]
        return etree.tostring(fragment,method='xml',encoding='unicode')
    files={}; properties={}
    version=re.search(r'\b4\.\d+\.\d+\b',pages[base][1].get_text(' ',strip=True))
    version=version.group() if version else 'published online edition'
    for url,(_,content,title) in pages.items():
        body=clean(url,content)
        if url==base:
            body+=f'<section><h2>About this EPUB</h2><p>Unofficial format conversion of the online edition, Lean {escape(version)}. Text by {AUTHOR}. Copyright Microsoft Corporation 2023 and Lean FRO, LLC 2023–2026. Licensed under <a href="{LICENSE}">CC BY 4.0</a>. <a href="{escape(base)}">Original online edition</a>; <a href="https://github.com/leanprover/fp-lean">source repository</a>. Changes: offline EPUB layout, navigation, and static code formatting; web-only interactions are not included.</p></section>'
        name=names[url]; files[name]=xhtml(title,body)
        properties[name]=' '.join(p for p,marker in [('svg','<svg'),('mathml','<math')] if marker in body)
    def nav_node(url):
        title=pages[url][2]
        nested=children[url]
        return '<li><a href="'+names[url]+'">'+escape(title)+'</a>'+('<ol>'+''.join(nav_node(x) for x in nested)+'</ol>' if nested else '')+'</li>'
    nav='<nav epub:type="toc" id="toc"><h1>Contents</h1><ol><li><a href="'+names[base]+'">Title page</a></li>'+''.join(nav_node(x) for x in children[base])+'</ol></nav>'
    files['nav.xhtml']=xhtml('Contents',nav); files['style.css']=CSS.encode()
    manifest=[]; spine=[]
    for i,(name,data) in enumerate(files.items()):
        media='application/xhtml+xml' if name.endswith('.xhtml') else 'text/css'
        prop='nav' if name=='nav.xhtml' else properties.get(name,'')
        manifest.append(f'<item id="f{i}" href="{name}" media-type="{media}"'+(f' properties="{prop}"' if prop else '')+'/>')
        if name in names.values(): spine.append(f'<itemref idref="f{i}"/>')
    for i,(name,data,mime) in enumerate(assets.values()):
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
    print(f'Created {out}: {len(pages)} reading pages, {len(assets)} images; Lean {version}.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('output',nargs='?',default='Functional Programming in Lean.epub'); p.add_argument('--base',default=BASE); args=p.parse_args()
    try: run(args.base,args.output)
    except Exception as e: sys.exit(f'Conversion failed: {e}')
