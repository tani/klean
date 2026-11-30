{
  description = "klean: a Lean 4 kernel in Koka using normalization by evaluation";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { self, nixpkgs }:
    let
      forEachSystem = nixpkgs.lib.genAttrs [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
    in
    {
      packages = forEachSystem (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          linux = pkgs.stdenv.hostPlatform.isLinux;
          llvm = pkgs.llvmPackages;
          cc = llvm.clang.override { inherit (llvm) bintools; };
          stdenv = if linux then pkgs.overrideCC pkgs.stdenv cc else pkgs.stdenv;
          fixtures = ./reference/nano-lean/tests/fixtures;
          train = linux && builtins.pathExists (fixtures + "/reduction.ndjson");
          trainingInputs = map (name: fixtures + "/${name}.ndjson") [
            "foundations" "inductive-boundaries" "primitives" "reduction"
            "theorem-reduction" "valid-deep-sparse-scope"
          ];
          klean = stdenv.mkDerivation {
            pname = "klean";
            version = "0.1.0";
            src = ./src;

            nativeBuildInputs = [ pkgs.koka ] ++ pkgs.lib.optional train llvm.llvm;
            buildInputs = [ pkgs.yyjson ];
            env.NIX_CFLAGS_COMPILE = pkgs.lib.optionalString linux "-flto=thin";

            buildPhase = ''
              runHook preBuild
              compile() { koka --cc="$CC" --cclib=yyjson -O3 "$@" klean.kk; }
              ${pkgs.lib.optionalString train ''
                NIX_CFLAGS_COMPILE="$NIX_CFLAGS_COMPILE -fprofile-generate" \
                  compile --builddir=.training -o trainer
                for input in ${builtins.concatStringsSep " " (map (p: "${p}") trainingInputs)}; do
                  LLVM_PROFILE_FILE="$PWD/%m.profraw" ./trainer "$input"
                done
                llvm-profdata merge -o klean.profdata *.profraw
                NIX_CFLAGS_COMPILE+=" -fprofile-use=$PWD/klean.profdata"
              ''}
              compile -o klean
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 klean "$out/bin/klean"
              runHook postInstall
            '';

            meta.mainProgram = "klean";
          };
        in
        {
          inherit klean;
          default = klean;
        });

      checks = forEachSystem (system:
        let pkgs = nixpkgs.legacyPackages.${system}; in {
          sha256 = pkgs.runCommand "klean-sha256-regression" { nativeBuildInputs = [ pkgs.koka ]; } ''
            cp ${./tests/sha256spec.kk} sha256spec.kk
            koka -i${./src} -o sha256spec sha256spec.kk
            ./sha256spec
            touch "$out"
          '';
          strategy = pkgs.runCommand "klean-search-regression" { nativeBuildInputs = [ pkgs.koka ]; } ''
            cp ${./tests/searchspec.kk} searchspec.kk
            koka -i${./src} -o searchspec searchspec.kk
            timeout 15 ./searchspec
            touch "$out"
          '';
          kernel = pkgs.runCommand "klean-regression" {} ''
            ${pkgs.python3}/bin/python ${self}/tests/check.py ${self.packages.${system}.klean}/bin/klean
            touch "$out"
          '';
        });

      devShells = forEachSystem (system: {
        default = nixpkgs.legacyPackages.${system}.mkShell {
          inputsFrom = [ self.packages.${system}.klean ];
        };
      });
    };
}
