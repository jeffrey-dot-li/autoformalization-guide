-- make4ht build file for the website. The default sequence runs bibtex, but the
-- guide uses biblatex with biber, so the sequence is spelled out here.
Make:add("biber", "biber ${input}")
Make:htlatex {}
Make:biber {}
Make:htlatex {}
Make:htlatex {}
Make:tex4ht {}
Make:t4ht {}
