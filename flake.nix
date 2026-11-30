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
          runtimeLibs = pkgs.lib.makeLibraryPath [ pkgs.glibc pkgs.stdenv.cc.cc.lib ];
          fixtures = ./reference/nano-lean/tests/fixtures;
          train = linux && builtins.pathExists (fixtures + "/reduction.ndjson");
          trainingInputs = map (name: fixtures + "/${name}.ndjson") [
            "foundations" "inductive-boundaries" "primitives" "reduction"
            "theorem-reduction" "valid-deep-sparse-scope"
          ];
          compile = profile: output: dir:
            let flags = pkgs.lib.optionalString linux ''
              --ccopts="-flto=thin -fomit-frame-pointer ${profile}" \
              --cclinkopts="-fuse-ld=lld -flto=thin -Wl,-rpath,${runtimeLibs} ${profile}"'';
            in ''koka --cc=clang --builddir=${dir} ${flags} --cclib=yyjson -O3 -o ${output} klean.kk'';
          klean = pkgs.stdenv.mkDerivation {
            pname = "klean";
            version = "0.1.0";
            src = ./src;

            nativeBuildInputs = [ pkgs.koka pkgs.clang pkgs.makeWrapper ]
              ++ pkgs.lib.optionals linux [ pkgs.lld ]
              ++ pkgs.lib.optional train pkgs.llvmPackages.llvm;
            buildInputs = [ pkgs.yyjson ];

            buildPhase = ''
              runHook preBuild
              ${pkgs.lib.optionalString train ''
                ${compile "-fprofile-generate" "trainer" ".training"}
                for input in ${builtins.concatStringsSep " " (map (p: "${p}") trainingInputs)}; do
                  LLVM_PROFILE_FILE="$PWD/%m.profraw" ./trainer "$input"
                done
                llvm-profdata merge -o klean.profdata *.profraw
              ''}
              ${compile (pkgs.lib.optionalString train "-fprofile-use=$PWD/klean.profdata") "klean" ".koka"}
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
