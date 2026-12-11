# Setup

This repository holds the Cubical Agda sources of the port. Build output and the
toolchain are not included. Agda writes interfaces under `_build/`, and the
scripts write logs under `logs/`.

## Requirements
* **Agda 2.8.0.2.** A prebuilt Linux binary is at
  https://github.com/agda/agda/releases/tag/v2.8.0.2
  (`Agda-v2.8.0.2-linux.tar.xz`; macOS and Windows builds are on the same page).
  Any Agda 2.8.0.2 build works, for example one installed with cabal or stack.
* **agda/cubical v0.9**, from
  https://github.com/agda/cubical/releases/tag/v0.9 (`cubical-0.9.tar.gz`)
  or `git clone --branch v0.9 https://github.com/agda/cubical`.

The library `shulman-cubical-port.agda-lib` depends on `cubical-0.9`, so Agda has
to be able to find that library by name.

## Paths used by the scripts
`build_all.sh`, `run-negcontrols.sh` and `run-negcontrols-n6.sh` read these
environment variables:

```
AGDA_BIN=agda
# default: `agda` on PATH

# AGDA_DIR is unset by default, so Agda uses ~/.agda
# (libraries file: ~/.agda/libraries)

# AGDA_LIBRARIES defaults to ~/.agda/libraries.
# Point it at another file named `libraries` to use that registry: the scripts
# then export AGDA_DIR as that file's directory. A local cubical v0.9 checkout
# is registered by listing its cubical.agda-lib in the libraries file.
```

CI (`.github/workflows/ci.yml`) sets `AGDA_BIN` and `AGDA_DIR` (see
`ci/`: `check-forbidden.sh` scans `src/Port` for postulates, TERMINATING pragmas and
holes outside comments; `check-neg-logs.sh` checks each negative control was rejected
for the expected reason).

Register cubical, then build:

```sh
mkdir -p ~/.agda
# cubical.agda-lib from a local cubical v0.9 checkout
echo "$HOME/cubical-0.9/cubical.agda-lib" >> ~/.agda/libraries

git clone https://github.com/HeywoodGeblomi/shulman-cubical-port
cd shulman-cubical-port
sha256sum -c SHA256SUMS
bash build_all.sh            # typechecks src/Everything.agda; nonzero on failure
bash run-negcontrols.sh      # N1-N6 must all be rejected
bash run-negcontrols-n6.sh   # N6 only
```

The first build compiles cubical, so it takes a while. If `./_build` does not
exist, Agda creates a normal `_build/` directory in the project.

## Using a different Agda location
If Agda is installed elsewhere, you can skip the scripts and call Agda directly.
Point `AGDA_DIR` at a directory whose `libraries` file lists your
`cubical.agda-lib`:

```sh
mkdir -p agda-dir
echo /path/to/cubical-0.9/cubical.agda-lib > agda-dir/libraries
AGDA_DIR=$PWD/agda-dir agda src/Everything.agda
# negative controls must fail:
for f in src/NegControls/*.agda; do AGDA_DIR=$PWD/agda-dir agda "$f" && echo "UNEXPECTED ACCEPT: $f"; done
```

Every `.agda` file starts with `{-# OPTIONS --cubical --safe --guardedness #-}`.

## Credits and dependencies
* **Agda 2.8.0.2**, the proof assistant used to check every file.
* **agda/cubical v0.9**, the Cubical Agda library this port depends on
  (`depend: cubical-0.9`). It is MIT-licensed; see its `LICENSE` file.
* **The mathematics.** The proofs follow M. Shulman, *Idempotents in
  intensional type theory*, Logical Methods in Computer Science 12(3:9), 2016,
  arXiv:1507.03634, and the Coq development that accompanies that paper.

## Build and negative-control commands
```sh
bash build_all.sh            # typechecks src/Everything.agda; nonzero on failure
bash run-negcontrols.sh      # every file in src/NegControls must be rejected
bash run-negcontrols-n6.sh   # N6 (constant retraction) only; must be rejected
sha256sum -c SHA256SUMS      # verifies the source, script and README hashes
```
The scripts honor `AGDA_BIN` (default: `agda` on `PATH`), `AGDA_DIR` (default:
unset, so Agda uses `~/.agda`), and `AGDA_LIBRARIES` (default:
`~/.agda/libraries`). See above for how to register cubical and how to run
Agda directly from another location.

## License
MIT; see `LICENSE`. To cite this port, see `CITATION.cff`.

## Related work
See [RELATED.md](RELATED.md) for existing formalizations of these results
(Shulman's Coq development, agda-unimath, agda/cubical, 1Lab) and how our
modules correspond to them.
