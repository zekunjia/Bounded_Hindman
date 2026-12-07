# Build and verification

Requires Git, Python 3.11 or later, and Lean 4.36.0, available through
[elan](https://github.com/leanprover/elan).

From the directory containing `lakefile.toml`:

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 scripts/bootstrap.py
lake build
```

Initial setup requires internet access and several gigabytes of disk space.
The bootstrap downloads pinned dependencies, checks selected source hashes,
fetches the required Mathlib cache, and compiles the remaining dependencies.
It does not upload local files.

For an existing standalone Lean installation:

```sh
python3 scripts/bootstrap.py --lean-bin /path/to/lean/bin
PATH=/path/to/lean/bin:$PATH lake build
```

Use `--skip-cache` to compile Mathlib dependencies from source, or
`--sources-only` to fetch and verify sources without compiling them.

## Dependency pins

| Dependency | Revision |
| --- | --- |
| Lean | `v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| PaperLib | `91adefe6461210c45db016e24d90cbff62062886` |
| Additional randomness modules | `7ac9384a9a56002eb1a53b3216141703622ce0bc` |

[source-closure.json](dependencies/source-closure.json) records the selected
sources, imports, revisions, and SHA-256 hashes. The remaining pins are in
`lake-manifest.json`. The bootstrap installs scoped dependency configurations
and retains their upstream originals as `lakefile.upstream.toml`. Use the
bootstrap to reproduce this setup; `lake update` can change its dependencies.

## Verification

`lake build` checks every local mathematical module and the root import.
Warnings are treated as errors, including warnings about `sorry`.
To inspect a declaration's transitive axiom dependencies, use
`#print axioms DeclarationName` in a file importing `Bounded_Hindman`.
The standard permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

For a source rebuild, start from a fresh checkout and run
`python3 scripts/bootstrap.py --skip-cache`, followed by `lake build`.
