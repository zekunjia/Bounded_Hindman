# Formalized results

Lean formalizations of bounded finite-sums principles, stable Ramsey principles,
and computability-theoretic separations.

| Statement | Declaration |
| --- | --- |
| RCA₀ + $\mathsf{HT}^{\le 2}_2$ implies D²₂. | `BoundedHindman.modelsDTwo_of_modelsHTTwo` |
| RCA₀ + $\mathsf{HT}^{\le 2}_2$ implies BΣ⁰₂ and SRT²₂. | `BoundedHindman.modelsBSigmaTwo_and_modelsSRTTwo_of_modelsHTTwo` |
| ACA₀ implies $\mathsf{HT}^{\le 2}_2$. | `BoundedHindman.modelsHTTwo_of_modelsACA0` |
| A computable binary exact-two coloring has a null class of solution-computing oracles. | `BoundedHindman.Separation.exists_computable_null_exactTwo_instance` |
| An ω-model satisfies RCA₀ + RRT²₂ and fails $\mathsf{HT}^{=2}_2$. | `BoundedHindman.Separation.exists_omegaModel_RRTTwo_not_HTExactTwo` |
| A set computes a function DNC relative to ∅′ but computes no solution to a specified computable exact-two coloring. | `BoundedHindman.Separation.exists_dnc_degree_missing_computable_instance` |

$\mathsf{HT}^{\le 2}_2$ requires a common color on positive singletons and sums of
two distinct elements of an unbounded set. $\mathsf{HT}^{=2}_2$ requires a common
color only on the sums.
RRT²₂ is the rainbow Ramsey principle for pairs with each color used at most
twice.

The implications are semantic statements over arbitrary encoded arithmetic
models, including nonstandard models. Solutions belong to the specified
second-order domain. The separation constructs an ω-model over ℕ. The bounding
conclusion is the full Σ⁰₂-bounding scheme with number and set parameters.

## Build

Install Git, Python 3.11 or later, and Lean through
[elan](https://github.com/leanprover/elan). Initial dependency setup requires
internet access.

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 scripts/bootstrap.py
lake build
```

The toolchain and dependency revisions are pinned. See [BUILD.md](BUILD.md) for
setup options and [dependency attribution](dependencies/ATTRIBUTION.md) for
upstream sources.

## Use

```lean
import Bounded_Hindman
```

## Verify assumptions

```sh
lake env lean scripts/Check.lean
```

This prints the axiom dependencies of the main results and selected intermediate
results. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The build treats warnings, including unfinished proofs, as errors.
