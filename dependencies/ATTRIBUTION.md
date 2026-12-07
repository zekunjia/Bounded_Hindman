# Dependency attribution

The bootstrap preserves downloaded mathematical sources, source headers, and
upstream license files. [source-closure.json](source-closure.json) records each
selected source, its public repository and revision, and its SHA-256 hash.

## Mathlib and TauCeti

- [Mathlib](https://github.com/leanprover-community/mathlib4), maintained by the Lean community.
- [TauCeti](https://github.com/TauCetiProject/TauCeti).

Their source headers and licenses apply to their respective code.

## PaperLib

Dependencies are selected from
[Formal Papers](https://github.com/google-deepmind/formal-papers), revision
`91adefe6461210c45db016e24d90cbff62062886`.

The finite-prefix representation and finite-use argument in
`Bounded_Hindman/SeparationOracleCylinders.lean` are adapted from the Apache-2.0
module `PaperLib/Computability/AlgorithmicRandomness/Relativized/VanLambalgen.lean`.
The local version proves and exports output-cylinder lemmas against TauCeti's
oracle evaluator.

## Leftmost random sequence

Four modules come from the formalization of Ang Li,
*Introenumerability, Autoreducibility, and Randomness*,
[arXiv:2402.08247v1](https://arxiv.org/abs/2402.08247v1),
[DOI:10.1017/jsl.2023.95](https://doi.org/10.1017/jsl.2023.95):

- `Papers.arxiv_2402_08247.Defs`
- `Papers.arxiv_2402_08247.ArithmeticalHierarchy`
- `Papers.arxiv_2402_08247.RandomnessHierarchy`
- `Papers.arxiv_2402_08247.LeftmostRandomness`

The sources are from
[Formal Papers 2024](https://github.com/google-deepmind/formal-papers-2024),
revision `7ac9384a9a56002eb1a53b3216141703622ce0bc`, under
`arxiv/2402.08247/Papers/arxiv_2402_08247/`.

The source paper is copyright 2023 Ang Li and licensed under CC BY 4.0.
The upstream Lean files retain their adaptation and attribution notice and are
used unchanged. No endorsement by the author is implied.
