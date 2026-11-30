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
          gccFlags = pkgs.lib.optionalString linux "-O3 -march=native -mtune=native -flto";
          klean = pkgs.stdenv.mkDerivation {
            pname = "klean";
            version = "0.1.0";
            src = ./src;

            nativeBuildInputs = [ pkgs.koka pkgs.makeWrapper ];
            buildInputs = [ pkgs.yyjson ];
            preferLocalBuild = linux;
            allowSubstitutes = !linux;

            buildPhase = ''
              runHook preBuild
              ${pkgs.lib.optionalString linux "export NIX_ENFORCE_NO_NATIVE=0"}
              koka -O3 --cc="$CC" --ccopts="${gccFlags}" --cclinkopts="${gccFlags}" \
                --cclib=yyjson -o klean klean.kk
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              install -Dm755 klean "$out/bin/klean"
              install -Dm755 klean-parallel "$out/bin/klean-parallel"
              wrapProgram "$out/bin/klean-parallel" --prefix PATH : ${pkgs.lib.makeBinPath [ pkgs.coreutils ]}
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
            ${pkgs.python3}/bin/python ${self}/tests/parallel.py ${self.packages.${system}.klean}/bin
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
