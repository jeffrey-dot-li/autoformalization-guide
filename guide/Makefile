# Guide build. Run from guide/ (or `make -C guide`).
#
#   make          build main.pdf (with bibliography, via latexmk)
#   make watch    rebuild on save
#   make clean    remove intermediate files
#   make distclean clean + remove _build/
#   make web      build the website into _site/ (HTML from the same main.tex)

.PHONY: all watch clean distclean check gates require-tex web

# latexmk/texlive come from the devenv environment, not the bare shell. Failing
# with a clear message beats a bare "latexmk: No such file or directory" (exit 127).
require-tex:
	@command -v latexmk >/dev/null 2>&1 || { \
	  echo "latexmk not found: run inside the dev environment (direnv allow, or: devenv shell)"; \
	  exit 1; }

all: require-tex _build/main.pdf

# -outdir keeps the PDF in _build/. It is not in latexmkrc, so that Overleaf
# (which reads latexmkrc) is not affected.
_build/main.pdf: main.tex refs.bib $(wildcard listings/*.tex)
	latexmk -pdf -outdir=_build -interaction=nonstopmode main.tex
	@echo "wrote $@"

watch:
	latexmk -pvc -pdf -outdir=_build main.tex

clean:
	latexmk -c -outdir=_build

distclean:
	latexmk -C -outdir=_build

# Fail loudly on undefined references/citations, and on backslashes hidden inside
# the verbatim \lean{...} macro. \lean is \lstinline-based, so a backslash inside
# it is printed literally (``\dots'' renders as ``\dots''), and a raw backslash can
# even derail listings' scanner -- see main.tex and .claude/memory/tex-guide-build.md.
check: _build/main.pdf
	@! grep -qE "LaTeX Warning: (Reference|Citation).*undefined" _build/main.log \
	  || { echo "FAIL: undefined reference or citation"; grep -nE "Warning: (Reference|Citation)" _build/main.log; exit 1; }
	@! grep -qnE '\\lean\{[^}]*\\[a-zA-Z_][^}]*\}' main.tex \
	  || { echo "FAIL: backslash inside a verbatim \lean{...} (it will print literally):"; \
	       grep -nE '\\lean\{[^}]*\\[a-zA-Z_][^}]*\}' main.tex; exit 1; }
	@! grep -qnP '\\lean\{[^}]*[^\x00-\x7F]' main.tex \
	  || { echo "FAIL: non-ASCII inside \lean{...} (write symbols in math mode: $\\to$, $\\exists!$, $\\alpha$):"; \
	       grep -nP '\\lean\{[^}]*[^\x00-\x7F]' main.tex; exit 1; }
	@! grep -qnP '\\lean\{\s*/' main.tex \
	  || { echo "FAIL: \lean{...} starting with '/' derails the listings scanner (the language defines '/-' as a comment):"; \
	       grep -nP '\\lean\{\s*/' main.tex; exit 1; }
	@echo "OK: no undefined refs/citations; no escapes, non-ASCII or leading-slash inside \lean"

gates:
	python3 ../scripts/check-proof-lengths.py .
	../scripts/check-gates.sh

# Website. The HTML comes from the same main.tex as the PDF, through tex4ht
# (make4ht, part of texlive), so the two cannot drift apart. Page-level changes go
# in web/style.css and web/guide.cfg, not in main.tex.
web: require-tex _build/main.pdf
	rm -rf _site _web && mkdir -p _web
	cp -r main.tex refs.bib listings web/guide.cfg web/build.lua _web/
	cd _web && make4ht -u -c guide.cfg -e build.lua -d ../_site main.tex "mathjax,2"
	cat web/style.css >> _site/main.css
	cp _site/main.html _site/index.html
	cp _build/main.pdf _site/guide.pdf
	sed -i 's|<body>|<body><nav class="site"><a href="index.html">Contents</a> \&middot; <a href="guide.pdf">PDF version</a></nav>|' _site/*.html
	@# MathJax skips <pre> and <code> by default, but the Lean listings contain math
	@# (the literate table in main.tex), so let it typeset inside them.
	sed -i "s|tex: { tags: \"ams\", },|tex: { tags: \"ams\" }, options: { skipHtmlTags: ['script','noscript','style','textarea','annotation','annotation-xml'] },|" _site/*.html
	rm -rf _web
	@echo "wrote _site/index.html"
