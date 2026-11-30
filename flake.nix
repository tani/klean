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
          runtimeLibs = pkgs.lib.makeLibraryPath [ pkgs.openssl pkgs.glibc pkgs.stdenv.cc.cc.lib ];
          linkTimeOptions = pkgs.lib.optionalString linux
            "--ccopts='-flto=thin -fomit-frame-pointer' --cclinkopts='-fuse-ld=lld -flto=thin -Wl,-rpath,${runtimeLibs}'";
          klean = pkgs.stdenv.mkDerivation {
            pname = "klean";
            version = "0.1.0";
            src = ./src;

            nativeBuildInputs = [ pkgs.koka pkgs.clang ] ++ pkgs.lib.optionals linux [ pkgs.lld ];
            buildInputs = [ pkgs.yyjson pkgs.openssl ];

            buildPhase = ''
              runHook preBuild
              koka --cc=clang ${linkTimeOptions} --cclib='yyjson;crypto' -O3 -o klean klean.kk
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
