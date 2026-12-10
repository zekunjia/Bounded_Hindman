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

The PaperLib code adapted below is licensed under Apache-2.0. A copy of the
upstream [license](licenses/Apache-2.0.txt) is included unchanged.

The finite-prefix representation and finite-use argument in
[SeparationOracleCylinders.lean](../Bounded_Hindman/SeparationOracleCylinders.lean)
are adapted from
[VanLambalgen.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/AlgorithmicRandomness/Relativized/VanLambalgen.lean).
The local version proves and exports output-cylinder lemmas against TauCeti's
oracle evaluator.

Seven helpers are adapted from private PaperLib declarations, and three
declarations in `DTwoApproximation.lean` are adapted from the proof of a public
PaperLib theorem, all at the same revision:

| Local module | Local declarations | PaperLib source |
| --- | --- | --- |
| [SeparationComputability.lean](../Bounded_Hindman/SeparationComputability.lean) | `comp_list_map` | `computableIn_list_map_nat` in [TuringIdeal.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/TuringIdeal.lean#L49-L59) |
| [SeparationComputability.lean](../Bounded_Hindman/SeparationComputability.lean) | `comp_cond` | `computableIn_cond` in [Cohesive.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/Simple/Cohesive.lean#L73-L77) |
| [SeparationComputability.lean](../Bounded_Hindman/SeparationComputability.lean) | `comp_find_nat` | `computableIn_find_nat` in [EffectiveHindman.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/TuringDegree/EffectiveHindman.lean#L239-L260) |
| [SeparationComputability.lean](../Bounded_Hindman/SeparationComputability.lean) | `rec_find_nat` | `recursiveIn_rfind_bool` in [Enumeration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/TuringDegree/SingleOracle/Enumeration.lean#L523-L535) |
| [SeparationRandomFiberEffective.lean](../Bounded_Hindman/SeparationRandomFiberEffective.lean) | `re_exists` | `rePred_exists_primcodable` in [RealRandomness.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/AlgorithmicRandomness/RealRandomness.lean#L98-L128) |
| [SeparationRandomFiberEffective.lean](../Bounded_Hindman/SeparationRandomFiberEffective.lean) | `re_all_list` | `rePred_forall_mem_list` in [EffectiveSpace.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/AlgorithmicRandomness/EffectiveSpace.lean#L181-L220) |
| [SeparationSturmianComputable.lean](../Bounded_Hindman/SeparationSturmianComputable.lean) | `computable_ratFloor` | `computable_rat_floor` in [SolovayReducibility.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Computability/ComputableAnalysis/SolovayReducibility.lean#L461-L475) |
| [DTwoApproximation.lean](../Bounded_Hindman/DTwoApproximation.lean) | `packedFormula`, `isSigma0_packedFormula`, `holds_packedFormula_iff` | The construction in the existential case of the public theorem `exists_single_ex_of_isSigma1` in [WeakArithmetic.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/WeakArithmetic.lean#L108-L143) |

The local adaptations rename and export the helpers in this project's namespaces
and adjust their proof terms. In particular, `comp_list_map` generalizes list
elements from natural numbers to an inhabited primcodable type, `re_all_list`
uses `List.all` instead of a Boolean fold, and `computable_ratFloor` uses the
standard integer-encoding declarations. The `DTwoApproximation` declarations
extract the formula, its Sigma_0 proof, and a semantic equivalence at a fixed
pair code using `ExpArith.mUnpair1` and `ExpArith.mUnpair2`. The local module
headers identify these adaptations and retain the copyright and author notices
from `RealRandomness.lean` and `SolovayReducibility.lean`.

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
