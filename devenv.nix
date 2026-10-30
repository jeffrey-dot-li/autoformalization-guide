{
  pkgs,
  lib,
  config,
  inputs,
  ...
}: {
  env.UV = "1";

  packages = with pkgs; [
    elan
    nodejs # node/npx, for PDF-reading MCP servers
    # TeX toolchain for guide/.
    #
    # scheme-full, deliberately, after scheme-medium cost three rounds of
    # "File `X.sty' not found": scheme-medium has no enumitem, csquotes,
    # tcolorbox, cleveref, biblatex, tikzfill or pdfcol, and no biber binary.
    # Guessing from scheme names does not work (scheme-medium sounds like it
    # should carry biblatex; it does not). scheme-full costs a few GB of Nix
    # store and removes the whole failure class for a document that will keep
    # growing. latexmk and biber are still named explicitly for the binaries.
    (texlive.combine {
      inherit (texlive) scheme-full latexmk biber;
    })
  ];

  git-hooks.hooks = {
    alejandra.enable = true;
    lake-build = {
      enable = true;
      name = "lake build";
      entry = "${pkgs.bash}/bin/bash -c 'lake build'";
      language = "system";
      pass_filenames = false;
      stages = ["pre-commit"];
    };
  };

  languages = {
    python = {
      package = pkgs.python312;
      libraries = [
      ];
      enable = true;
      uv = {
        enable = true;
      };
      venv.enable = true;
    };
  };
}
