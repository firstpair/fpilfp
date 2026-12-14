#!/usr/bin/env bash
# Publish build/site/ (built by scripts/build_all.sh) to the gh-pages branch,
# which GitHub Pages serves at https://firstpair.github.io/fpilfp/.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
site="$root/build/site"
[ -f "$site/index.html" ] || { echo "build/site is missing; run scripts/build_all.sh" >&2; exit 1; }
remote="$(git -C "$root" remote get-url origin)"
commit="$(git -C "$root" rev-parse --short HEAD)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -R "$site/." "$work/"
touch "$work/.nojekyll"
git -C "$work" init -q -b gh-pages
git -C "$work" add -A
git -C "$work" -c user.name="$(git -C "$root" config user.name)" -c user.email="$(git -C "$root" config user.email)" \
  commit -q -m "Web edition built from $commit"
git -C "$work" push -q --force "$remote" gh-pages
echo "pushed gh-pages (from $commit)"
