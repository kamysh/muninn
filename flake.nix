{
  description = "muninn: indexed code search MCP server for Claude Code";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, rust-overlay, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        # crates.io's data-access filter 403s the default UA nixpkgs's
        # `fetchurl` sends on linux (darwin's curl slips through). Reproduces on
        # any linux machine with a cold store. Inject a contact-bearing UA on
        # crates.io URLs so rustPlatform's per-crate downloads succeed; every
        # other fetchurl is untouched.
        cratesIoUa = "muninn-build (https://github.com/kamysh/muninn)";
        cratesIoUaOverlay = (final: prev: {
          fetchurl = args:
            let
              urls = args.urls or (if args ? url then [ args.url ] else [ ]);
              hitsCratesIo = builtins.any
                (u: prev.lib.hasPrefix "https://crates.io/" u
                  || prev.lib.hasPrefix "http://crates.io/" u)
                urls;
            in
            if hitsCratesIo
            then prev.fetchurl (args // {
              curlOptsList = (args.curlOptsList or [ ]) ++ [ "-A" cratesIoUa ];
            })
            else prev.fetchurl args;
        });
        overlays = [ (import rust-overlay) cratesIoUaOverlay ];
        pkgs = import nixpkgs { inherit system overlays; };

        rustToolchain = pkgs.rust-bin.stable.latest.default.override {
          extensions = [ "rust-src" "clippy" "rustfmt" "rust-analyzer" ];
        };

        agdaWithStdlib = pkgs.agda.withPackages (ps: [ ps.standard-library ]);

        # The local embedding backend is model2vec (static embeddings) — no ONNX
        # runtime, no Pyke archive, no openssl. It is almost pure-Rust; the one
        # C/C++ dependency is `tokenizers → esaxx-rs` (libstdc++), which only
        # matters for the x86_64-linux static link (see muninn-static below).
        commonAttrs = {
          version = "2.0.1";
          src = ./.;
          cargoLock = {
            lockFile = ./Cargo.lock;
            outputHashes = {
              "kryzhen-2.0.3" = "sha256-ayDNOe77ReHptdOCxZ1CiKtJ/+BW7aSbdDf59PncOdM=";
              "tree-sitter-agda-1.3.3" = "sha256-LUHEQVbKkHE36VMkALeEndq8TgtXEqdEuSJtQOqZCQI=";
              "tree-sitter-rocq-0.2.0" = "sha256-LZIYvmkcZE43/nnQpJI0rmUlteqF7pVMDBBGF9mXo9I=";
            };
          };
          nativeBuildInputs = [ pkgs.pkg-config ];
          # Tests need a Postgres + downloaded model; run them in the dev
          # shell via `cargo nextest` instead.
          doCheck = false;
          meta = {
            description = "Code search and repository knowledge for AI coding agents through MCP";
            homepage = "https://github.com/kamysh/muninn";
            license = pkgs.lib.licenses.asl20;
            mainProgram = "muninn";
          };
        };

        # Nix-managed install (may carry a few /nix/store refs, e.g. libiconv
        # on darwin). Use `nix profile install .` to keep them as a GC root.
        #
        # native-tls (pulled in unconditionally by postgres-native-tls) needs
        # openssl-sys, so this package needs pkgs.openssl explicitly — nothing
        # else in the build propagates it. This was missing and building
        # anyway (implicitly, via some other propagated buildInput) until a
        # `nix flake update` nixpkgs bump broke that implicit path with
        # "Could not find directory of OpenSSL installation"; muninnStatic
        # below already carries the equivalent fix for pkgsStatic.
        muninn = pkgs.rustPlatform.buildRustPackage (commonAttrs // {
          pname = "muninn";
          buildInputs = [ pkgs.openssl ];
        });

        # Portable static build: pkgsStatic links everything reachable
        # statically — no /nix/store refs (only Apple system frameworks on
        # darwin; fully static on linux musl).
        #
        # model2vec-rs pulls in `tokenizers → esaxx-rs`, which is C++, so the
        # binary links libstdc++.a. On x86_64 musl, libstdc++.a's eh_personality.o
        # has R_X86_64_32S relocations that can't appear in a PIE, and pkgsStatic
        # defaults to -static-pie — so disable PIE for that one target. (darwin
        # and aarch64-linux link fine without this.)
        muninnStatic = pkgs.pkgsStatic.rustPlatform.buildRustPackage (commonAttrs // {
          pname = "muninn-static";
          buildInputs = pkgs.lib.optionals (pkgs.lib.hasSuffix "linux" system) [
            pkgs.pkgsStatic.openssl
          ];
          nativeBuildInputs = pkgs.lib.optionals (pkgs.lib.hasSuffix "linux" system) [
            pkgs.pkgsStatic.pkg-config
          ];
        } // pkgs.lib.optionalAttrs (system == "x86_64-linux") {
          RUSTFLAGS = "-C relocation-model=static";
        });

      in
      {
        packages = {
          default = muninn;
          muninn = muninn;
          muninn-static = muninnStatic;
        };

        devShells.default = pkgs.mkShell {
          name = "muninn-dev";

          packages = [
            rustToolchain
            pkgs.cargo-watch
            pkgs.cargo-nextest

            pkgs.sqlx-cli
            pkgs.postgresql_16  # psql client only

            agdaWithStdlib

            pkgs.pkg-config

            pkgs.just
            pkgs.git
          ] ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.bubblewrap ];

          nativeBuildInputs = [ pkgs.pkg-config ];
          buildInputs = [ pkgs.openssl ];

          shellHook = ''
            export DATABASE_URL="''${DATABASE_URL:-postgresql://localhost/muninn_dev}"
            export TEST_DATABASE_URL="''${TEST_DATABASE_URL:-postgresql://localhost/muninn_test}"

            echo "muninn dev shell"
            echo "  Rust:  $(rustc --version)"
            echo "  Agda:  $(agda --version)"
            echo "  DATABASE_URL=$DATABASE_URL"
          '';
        };
      }
    );
}
