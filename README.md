# Bounded sums and Ramsey principles

These Lean 4 proofs establish upper and lower bounds for $`\mathsf{HT}^{\le2}_{2}`$, construct an omega-model of $`\mathsf{RCA}_0+\mathsf{RRT}^{2}_{2}+\neg\mathsf{HT}^{=2}_{2}`$, and produce a computable coloring such that the oracles computing an exact-two solution form a null set.

## Diagram of standard principles

The comparisons are over $`\mathsf{RCA}_0`$. Black arrows show implications. The red dashed arrow from $`\mathsf{RRT}^{2}_{2}`$ to $`\mathsf{HT}^{=2}_{2}`$ shows a nonimplication witnessed by an omega-model. An omitted arrow carries no assertion. The [notation table](#notation-and-principles) defines the principles.

![Implications over RCA zero: ACA zero implies bounded Hindman for singletons and pairs, which implies exact-two Hindman and D two two. D two two is equivalent to stable Ramsey for pairs and implies Sigma two bounding, which is equivalent to the infinite pigeonhole principle for every positive number of colors in the model. A red dashed arrow from rainbow Ramsey for pairs to exact-two Hindman records an omega-model nonimplication.](docs/diagrams/bounded_hindman.svg)

The implication from $`\mathsf{HT}^{\le2}_{2}`$ to $`\mathsf{HT}^{=2}_{2}`$ follows immediately by keeping the same solution and dropping the requirement on singletons. The other implications and the separation are given by the Lean declarations in the tables below.

## Main results

For the next two tables, fix $`(M,\mathcal S)\models\mathsf{RCA}_0`$, where $`\mathcal S\subseteq\mathcal P(M)`$. These results hold for arbitrary arithmetic models, including nonstandard models. The colorings are coded in $`\mathcal S`$, and the solution sets belong to $`\mathcal S`$. See [model conventions](#model-conventions).

### Hindman implications

| Statement over $`\mathsf{RCA}_0`$ | Lean declaration |
| --- | --- |
| $`\mathsf{ACA}_0\Rightarrow\mathsf{HT}^{\le2}_{2}`$. | `BoundedHindman.modelsHTTwo_of_modelsACA0` |
| $`\mathsf{HT}^{\le2}_{2}\Rightarrow\mathsf D^{2}_{2}`$. | `BoundedHindman.modelsDTwo_of_modelsHTTwo` |
| $`\mathsf{HT}^{\le2}_{2}\Rightarrow\mathsf B\Sigma^{0}_{2}+\mathsf{SRT}^{2}_{2}`$. The bounding conclusion allows both number and set parameters. | `BoundedHindman.modelsBSigmaTwo_and_modelsSRTTwo_of_modelsHTTwo` |

Dzhafarov, Jockusch, Solomon, and Westrick proved that $`\mathsf{HT}^{\le2}_{2}`$ implies $`\mathsf{SRT}^{2}_{2}`$ over $`\mathsf{RCA}_0+\mathsf B\Pi^{0}_{1}`$, where $`\mathsf B\Pi^{0}_{1}`$ is bounding for $`\Pi^{0}_{1}`$ formulas [DJSW17](#references). The implication formalized here holds over $`\mathsf{RCA}_0`$, removing the additional bounding assumption.

### Lean proofs of known results

Chong, Lempp, and Yang proved over $`\mathsf{RCA}_0`$ that $`\mathsf D^{2}_{2}`$ implies $`\mathsf B\Sigma^{0}_{2}`$, completing the equivalence between $`\mathsf D^{2}_{2}`$ and $`\mathsf{SRT}^{2}_{2}`$ [CLY10, Theorem 1.4](#references). Hirst proved that $`\mathsf{RT}^{1}_{\lt\infty}`$ is equivalent to $`\mathsf B\Pi^{0}_{1}`$, and hence to $`\mathsf B\Sigma^{0}_{2}`$, over $`\mathsf{RCA}_0`$ [Hirst87, Theorem 6.4, pp. 104–105](#references); a proof is also given in [CJS01, Theorem 2.10](#references).

The formulation of $`\mathsf D^{2}_{2}`$ using stable colorings of pairs (equivalently, stable binary arrays) and its $`\Delta^{0}_{2}`$-subset formulation are equivalent over $`\mathsf{RCA}_0`$ by Shoenfield's limit lemma [BDDSV24, discussion following Definition 1.3](#references).

| Statement over $`\mathsf{RCA}_0`$ | Lean declaration |
| --- | --- |
| $`\mathsf D^{2}_{2}\Leftrightarrow\mathsf{SRT}^{2}_{2}`$. | `BoundedHindman.modelsDTwo_iff_modelsSRTTwo` |
| $`\mathsf D^{2}_{2}`$ is equivalent to the following: every $`\Delta^{0}_{2}`$-definable $`A\subseteq M`$ has an unbounded $`G\in\mathcal S`$ contained in $`A`$ or in $`M\setminus A`$. Number and set parameters are allowed. | `BoundedHindman.modelsDTwo_iff_modelsDeltaTwoSubset` |
| $`\mathsf D^{2}_{2}`$ implies $`\mathsf{RT}^{1}_{\lt \infty}`$ and $`\mathsf B\Sigma^{0}_{2}`$. In the pigeonhole principle, the positive number of colors is an element of $`M`$ and may be nonstandard. | `BoundedHindman.modelsRT1Infty_of_modelsDTwo`; `BoundedHindman.modelsBSigmaTwo_of_modelsDTwo` |
| $`\mathsf B\Sigma^{0}_{2}\Leftrightarrow\mathsf{RT}^{1}_{\lt\infty}`$. | `modelsBSigma_two_iff_modelsRT1Infty` (from [PaperLib](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/WeakSubsystemEquiv.lean#L397-L401)) |

### Computability and separations

These statements concern the standard natural numbers $`\mathbb N`$. An exact-two solution to $`c:\mathbb N\to\lbrace0,1\rbrace`$ is an infinite $`H\subseteq\mathbb N_{\gt 0}`$ on whose sums of two distinct elements $`c`$ is constant. The [computability definitions](#computability-and-null-classes) specify the measure and relative DNC condition.

| Statement | Lean declaration |
| --- | --- |
| There is a computable $`c:\mathbb N\to\lbrace0,1\rbrace`$ such that the set of oracles $`X\in2^{\mathbb N}`$ computing an exact-two solution to $`c`$ has fair-coin measure zero. | `BoundedHindman.Separation.exists_computable_null_exactTwo_instance` |
| There is an omega-model $`(\mathbb N,\mathcal S)\models\mathsf{RCA}_0+\mathsf{RRT}^{2}_{2}+\neg\mathsf{HT}^{=2}_{2}`$. A computable coloring coded in $`\mathcal S`$ has no exact-two solution in $`\mathcal S`$. | `BoundedHindman.Separation.exists_omegaModel_RRTTwo_not_HTExactTwo`; `BoundedHindman.Separation.exists_countermodel_with_computable_instance` |
| There are a computable $`c:\mathbb N\to\lbrace0,1\rbrace`$, a set $`A\subseteq\mathbb N`$, and a total $`g:\mathbb N\to\mathbb N`$ such that $`g`$ is DNC relative to $`\varnothing'`$ and $`g\le_T A`$, while no set $`H\subseteq\mathbb N`$ with $`H\le_T A`$ is an exact-two solution to $`c`$. | `BoundedHindman.Separation.exists_dnc_degree_missing_computable_instance` |
| For $`Z\subseteq\mathbb N`$, if $`f:[\mathbb N]^2\to\mathbb N`$ is a $`Z`$-computable coloring with each color used at most twice, and $`g:\mathbb N\to\mathbb N`$ is DNC relative to $`Z'`$, then $`Z`$ and $`g`$ compute an infinite set on whose pairs $`f`$ is injective. | `BoundedHindman.Separation.exists_rainbow_computableIn` |

Joseph S. Miller's unpublished theorem identifies $`\mathsf{RRT}^{2}_{2}`$, over $`\mathsf{RCA}_0`$, with the existence, for every set $`Z`$, of a function DNC relative to $`Z'`$ [CDHJSW19, §4](#references). The last row formalizes the direction from DNC functions to rainbows as a relativized computability theorem over $`\mathbb N`$.

## Notation and principles

For a model $`(M,\mathcal S)`$, number variables range over $`M`$ and set variables over $`\mathcal S\subseteq\mathcal P(M)`$. An unbounded set $`H\subseteq M`$ satisfies: for every $`b\in M`$, there is $`x\in H`$ with $`b\lt x`$. This is the meaning of an infinite solution in the model. Write $`[M]^2`$ for pairs $`\lbrace x,y\rbrace`$ with $`x,y\in M`$ and $`x\lt y`$.

For $`H\subseteq M_{\gt 0}`$, put

```math
\mathrm{FS}^{=2}(H)=\lbrace x+y\mid x,y\in H,\ x\lt y\rbrace,
```

```math
\mathrm{FS}^{\le2}(H)=H\cup\mathrm{FS}^{=2}(H).
```

| Notation | Meaning in $`(M,\mathcal S)`$ |
| --- | --- |
| $`\mathsf{RCA}_0`$ | $`\Delta^{0}_{1}`$ comprehension and $`\Sigma^{0}_{1}`$ induction, with number and set parameters. |
| $`\mathsf{ACA}_0`$ | $`\mathsf{RCA}_0`$ together with arithmetical comprehension. |
| $`\mathsf{HT}^{\le2}_{2}`$ (bounded Hindman principle for at most two summands and two colors) | Every coded coloring $`c:M\to\lbrace0,1\rbrace`$ has an unbounded $`H\in\mathcal S`$, with $`H\subseteq M_{\gt 0}`$, such that $`c`$ is constant on $`\mathrm{FS}^{\le2}(H)`$. The singleton and pair sums have one common color. |
| $`\mathsf{HT}^{=2}_{2}`$ (bounded Hindman principle for exactly two summands and two colors) | Every coded coloring $`c:M\to\lbrace0,1\rbrace`$ has an unbounded $`H\in\mathcal S`$, with $`H\subseteq M_{\gt 0}`$, such that $`c`$ is constant on $`\mathrm{FS}^{=2}(H)`$. |
| $`\mathsf D^{2}_{2}`$ (the $`\Delta^{0}_{2}`$ infinite-subset principle) | Every coded stable array $`f:M^2\to\lbrace0,1\rbrace`$ has an unbounded $`G\in\mathcal S`$ on which the limiting value is constant. Over $`\mathsf{RCA}_0`$, equivalently, for every $`\Delta^{0}_{2}`$-definable $`A\subseteq M`$, some unbounded $`G\in\mathcal S`$ satisfies $`G\subseteq A`$ or $`G\subseteq M\setminus A`$. |
| $`\mathsf{SRT}^{2}_{2}`$ (stable Ramsey theorem for pairs and two colors) | Every coded stable coloring $`f:[M]^2\to\lbrace0,1\rbrace`$ has an unbounded $`H\in\mathcal S`$ such that $`f`$ is constant on $`[H]^2`$. |
| $`\mathsf{RRT}^{2}_{2}`$ (rainbow Ramsey theorem for pairs with color multiplicity at most two) | Every coded coloring $`f:[M]^2\to M`$ with each color used on at most two pairs has an unbounded $`H\in\mathcal S`$ such that $`f`$ is injective on $`[H]^2`$. |
| $`\mathsf{RT}^{1}_{\lt \infty}`$ (infinite pigeonhole principle) | For every $`k\in M`$ with $`k\gt 0`$, every coded coloring $`c:M\to[0,k)_M`$ has an unbounded color class. Here $`[0,k)_M=\lbrace i\in M\mid i\lt k\rbrace`$. |
| $`\mathsf B\Sigma^{0}_{2}`$ ($`\Sigma^{0}_{2}`$ bounding) | The full bounding scheme for $`\Sigma^{0}_{2}`$ formulas with number and set parameters, as specified below. |

The Hindman principles use distinct positive elements. For the exact-two principle, see [DJSW17, §4](#references) and [CDHJSW19](#references). In $`\mathsf{RRT}^{2}_{2}`$, the subscript bounds the number of pairs receiving a given color; the coloring may use arbitrarily many colors.

### Stable colorings and definable subsets

An array $`f:M^2\to\lbrace0,1\rbrace`$ is stable when, for every $`x\in M`$, there are $`e\in\lbrace0,1\rbrace`$ and $`t\in M`$ such that $`f(x,s)=e`$ for all $`s\in M`$ with $`s\geq t`$. The value $`e`$ and the stage $`t`$ may depend on $`x`$.

The conclusion of $`\mathsf D^{2}_{2}`$ gives one $`e\in\lbrace0,1\rbrace`$ and an unbounded $`G\in\mathcal S`$ such that

```math
\forall x\in G\;\exists t\in M\;\forall s\in M\;
\bigl(s\geq t\Longrightarrow f(x,s)=e\bigr).
```

For a pair coloring, stability concerns $`f(x,y)`$ as $`y\gt x`$ increases. The equivalence with the array formulation is `BoundedHindman.modelsSRTTwo_iff_pair_formulation`.

A set $`A\subseteq M`$ is $`\Delta^{0}_{2}`$-definable here when there are $`\Sigma^{0}_{2}`$ formulas $`\varphi(x,\bar p,\bar Z)`$ and $`\psi(x,\bar p,\bar Z)`$, with finite tuples $`\bar p`$ from $`M`$ and $`\bar Z`$ from $`\mathcal S`$, such that, for every $`x\in M`$,

```math
x\in A\quad\Longleftrightarrow\quad
(M,\mathcal S)\models\varphi(x,\bar p,\bar Z),
```

```math
x\notin A\quad\Longleftrightarrow\quad
(M,\mathcal S)\models\psi(x,\bar p,\bar Z).
```

The set $`A`$ need not itself belong to $`\mathcal S`$. The infinite-subset principle requires the unbounded subset $`G`$ to belong to $`\mathcal S`$. For $`(M,\mathcal S)\models\mathsf{RCA}_0`$, the existence of a coded stable approximation to such complementary definitions is proved in `BoundedHindman.exists_stable_approximation_of_complementary_sigmaTwo`.

### Bounding

For a $`\Sigma^{0}_{2}`$ formula $`\varphi(x,y,\bar p,\bar Z)`$, number parameters $`\bar p`$ from $`M`$, set parameters $`\bar Z`$ from $`\mathcal S`$, and $`a\in M`$, the premise is

```math
\forall x\lt a\;\exists y\in M\;
\varphi(x,y,\bar p,\bar Z).
```

The conclusion supplies one $`b\in M`$ such that

```math
\forall x\lt a\;\exists y\lt b\;
\varphi(x,y,\bar p,\bar Z).
```

The formulas are evaluated in $`(M,\mathcal S)`$. Both $`a`$ and $`b`$ may be nonstandard. The proof obtains this scheme from $`\mathsf D^{2}_{2}`$ through $`\mathsf{RT}^{1}_{\lt \infty}`$.

## Model conventions

The arithmetic language has $`0,1,+,\cdot,x\mapsto2^x,\leq`$ and set membership. Arithmetical formulas have only number quantifiers, no set quantifiers, and may use number and set parameters. For $`m\in\mathbb N`$, the Lean classes $`\Sigma^{0}_{m}`$ and $`\Pi^{0}_{m}`$ are strictly prenex over bounded matrices. They are not defined by closing a prenex class under additional bounded quantifiers.

Colorings, arrays, and functions are represented by sets in $`\mathcal S`$ using fixed numerical coding. In the general-model definitions, the Cantor pairing function for $`x,s\in M`$ is

```math
\langle x,s\rangle=\frac{(x+s)(x+s+1)}{2}+s.
```

Division is computed in $`M`$. For a binary coloring $`c:M\to\lbrace0,1\rbrace`$, its code is $`\lbrace x\in M\mid c(x)=1\rbrace`$. For a binary array $`f:M^2\to\lbrace0,1\rbrace`$, its code is $`\lbrace\langle x,s\rangle\mid x,s\in M,\ f(x,s)=1\rbrace`$. A function $`c:M\to M`$, including a coloring for $`\mathsf{RT}^{1}_{\lt\infty}`$, is coded when its graph $`\lbrace\langle x,c(x)\rangle\mid x\in M\rbrace`$ belongs to $`\mathcal S`$.

The implication theorems quantify over arbitrary $`(M,\mathcal S)`$. The separation modules use Mathlib's `Nat.pair` for pair colorings and function graphs. Their first-order part is $`\mathbb N`$: `ModelsRRTTwo` and `ModelsHTExactTwo` formalize the corresponding principles for omega-models. The countermodel satisfies the rainbow principle for every coloring coded in its second-order part, while one computable exact-two coloring has no solution there.

## Computability and null classes

For $`c:\mathbb N\to\lbrace0,1\rbrace`$, let $`\mathcal C_c`$ be the set of $`X\in2^{\mathbb N}`$ that compute an exact-two solution to $`c`$. Computing a solution $`H\subseteq\mathbb N`$ means computing its characteristic function, equivalently $`H\le_T X`$.

The null-instance theorem produces one computable $`c`$ such that

```math
\mu(\mathcal C_c)=0,
```

where $`\mu`$ is the fair-coin product measure on $`2^{\mathbb N}`$. Thus almost every oracle computes no solution to that same coloring.

For $`Z\subseteq\mathbb N`$, fix the effective enumeration $`(\Phi_e^Z)_{e\in\mathbb N}`$ of partial oracle-computable functions used by the computability library. A total function $`g:\mathbb N\to\mathbb N`$ is diagonally noncomputable (DNC) relative to $`Z`$ when, for every $`e\in\mathbb N`$,

```math
\Phi_e^Z(e)\downarrow
\quad\Longrightarrow\quad
g(e)\ne\Phi_e^Z(e).
```

The notation $`Z'`$ denotes the Turing jump; $`\varnothing'`$ is the halting set. For a function $`g`$ and a set $`A\subseteq\mathbb N`$, $`g\le_T A`$ means that $`A`$ computes the values of $`g`$.

The degree counterexample gives one $`A`$ computing a function DNC relative to $`\varnothing'`$ while computing no exact-two solution to a fixed computable coloring. The relative rainbow theorem, with $`Z=\varnothing`$, says that if $`f:[\mathbb N]^2\to\mathbb N`$ is computable and uses each color at most twice, every total $`g:\mathbb N\to\mathbb N`$ that is DNC relative to $`\varnothing'`$ computes an infinite set $`R\subseteq\mathbb N`$ on whose pairs $`f`$ is injective.

## Build and verify

Install Git, Python 3.11 or later, and Lean through [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 scripts/bootstrap.py
lake build
lake env lean scripts/Check.lean
```

The bootstrap fetches the pinned dependencies, checks the recorded hashes of the selected dependency files, and downloads the required Mathlib cache before compiling the remaining dependencies. Initial setup requires internet access. To compile the dependencies without downloading the cache, use `python3 scripts/bootstrap.py --skip-cache` in place of the bootstrap command above. See [build options](BUILD.md) and [dependency attribution](dependencies/ATTRIBUTION.md).

The build checks all mathematical modules and treats warnings, including unfinished-proof warnings, as errors. The final command prints the transitive axiom dependencies of the main results and selected supporting lemmas. Inspect the printed lists: the permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

To use the complete development, import the root module:

```lean
import Bounded_Hindman
```

The root module imports four entry points: the [lower-bound module](Bounded_Hindman/Reduction.lean), [bounding and stable Ramsey module](Bounded_Hindman/BoundingAndStableRamsey.lean), [upper-bound module](Bounded_Hindman/UpperBound.lean), and [separation module](Bounded_Hindman/Separation.lean). More specific proof locations are:

| Result | Module |
| --- | --- |
| Coded stable approximation to complementary $`\Sigma^{0}_{2}`$ definitions | [DTwoApproximation.lean](Bounded_Hindman/DTwoApproximation.lean) |
| $`\mathsf D^{2}_{2}`$–$`\Delta^{0}_{2}`$-subset equivalence | [DTwoFormulations.lean](Bounded_Hindman/DTwoFormulations.lean) |
| Pigeonhole and bounding consequences of # Bounded sums and Ramsey principles

These Lean 4 proofs establish upper and lower bounds for $`\mathsf{HT}^{\le2}_{2}`$, construct an omega-model of $`\mathsf{RCA}_0+\mathsf{RRT}^{2}_{2}+\neg\mathsf{HT}^{=2}_{2}`$, and produce a computable coloring such that the oracles computing an exact-two solution form a null set.

## Diagram of standard principles

The comparisons are over $`\mathsf{RCA}_0`$. Black arrows show implications. The red dashed arrow from $`\mathsf{RRT}^{2}_{2}`$ to $`\mathsf{HT}^{=2}_{2}`$ shows a nonimplication witnessed by an omega-model. An omitted arrow carries no assertion. The [notation table](#notation-and-principles) defines the principles.

![Implications over RCA zero: ACA zero implies bounded Hindman for singletons and pairs, which implies exact-two Hindman and D two two. D two two is equivalent to stable Ramsey for pairs and implies Sigma two bounding, which is equivalent to the infinite pigeonhole principle for every positive number of colors in the model. A red dashed arrow from rainbow Ramsey for pairs to exact-two Hindman records an omega-model nonimplication.](docs/diagrams/bounded_hindman.svg)

The implication from $`\mathsf{HT}^{\le2}_{2}`$ to $`\mathsf{HT}^{=2}_{2}`$ follows immediately by keeping the same solution and dropping the requirement on singletons. The other implications and the separation are given by the Lean declarations in the tables below.

## Main results

For the next two tables, fix $`(M,\mathcal S)\models\mathsf{RCA}_0`$, where $`\mathcal S\subseteq\mathcal P(M)`$. These results hold for arbitrary arithmetic models, including nonstandard models. The colorings are coded in $`\mathcal S`$, and the solution sets belong to $`\mathcal S`$. See [model conventions](#model-conventions).

### Hindman implications

| Statement over $`\mathsf{RCA}_0`$ | Lean declaration |
| --- | --- |
| $`\mathsf{ACA}_0\Rightarrow\mathsf{HT}^{\le2}_{2}`$. | `BoundedHindman.modelsHTTwo_of_modelsACA0` |
| $`\mathsf{HT}^{\le2}_{2}\Rightarrow\mathsf D^{2}_{2}`$. | `BoundedHindman.modelsDTwo_of_modelsHTTwo` |
| $`\mathsf{HT}^{\le2}_{2}\Rightarrow\mathsf B\Sigma^{0}_{2}+\mathsf{SRT}^{2}_{2}`$. The bounding conclusion allows both number and set parameters. | `BoundedHindman.modelsBSigmaTwo_and_modelsSRTTwo_of_modelsHTTwo` |

Dzhafarov, Jockusch, Solomon, and Westrick proved that $`\mathsf{HT}^{\le2}_{2}`$ implies $`\mathsf{SRT}^{2}_{2}`$ over $`\mathsf{RCA}_0+\mathsf B\Pi^{0}_{1}`$, where $`\mathsf B\Pi^{0}_{1}`$ is bounding for $`\Pi^{0}_{1}`$ formulas [DJSW17](#references). The implication formalized here holds over $`\mathsf{RCA}_0`$, removing the additional bounding assumption.

### Lean proofs of known results

Chong, Lempp, and Yang proved over $`\mathsf{RCA}_0`$ that $`\mathsf D^{2}_{2}`$ implies $`\mathsf B\Sigma^{0}_{2}`$, completing the equivalence between $`\mathsf D^{2}_{2}`$ and $`\mathsf{SRT}^{2}_{2}`$ [CLY10, Theorem 1.4](#references). Hirst proved that $`\mathsf{RT}^{1}_{\lt\infty}`$ is equivalent to $`\mathsf B\Pi^{0}_{1}`$, and hence to $`\mathsf B\Sigma^{0}_{2}`$, over $`\mathsf{RCA}_0`$ [Hirst87, Theorem 6.4, pp. 104–105](#references); a proof is also given in [CJS01, Theorem 2.10](#references).

The formulation of $`\mathsf D^{2}_{2}`$ using stable colorings of pairs (equivalently, stable binary arrays) and its $`\Delta^{0}_{2}`$-subset formulation are equivalent over $`\mathsf{RCA}_0`$ by Shoenfield's limit lemma [BDDSV24, discussion following Definition 1.3](#references).

| Statement over $`\mathsf{RCA}_0`$ | Lean declaration |
| --- | --- |
| $`\mathsf D^{2}_{2}\Leftrightarrow\mathsf{SRT}^{2}_{2}`$. | `BoundedHindman.modelsDTwo_iff_modelsSRTTwo` |
| $`\mathsf D^{2}_{2}`$ is equivalent to the following: every $`\Delta^{0}_{2}`$-definable $`A\subseteq M`$ has an unbounded $`G\in\mathcal S`$ contained in $`A`$ or in $`M\setminus A`$. Number and set parameters are allowed. | `BoundedHindman.modelsDTwo_iff_modelsDeltaTwoSubset` |
| $`\mathsf D^{2}_{2}`$ implies $`\mathsf{RT}^{1}_{\lt \infty}`$ and $`\mathsf B\Sigma^{0}_{2}`$. In the pigeonhole principle, the positive number of colors is an element of $`M`$ and may be nonstandard. | `BoundedHindman.modelsRT1Infty_of_modelsDTwo`; `BoundedHindman.modelsBSigmaTwo_of_modelsDTwo` |
| $`\mathsf B\Sigma^{0}_{2}\Leftrightarrow\mathsf{RT}^{1}_{\lt\infty}`$. | `modelsBSigma_two_iff_modelsRT1Infty` (from [PaperLib](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/WeakSubsystemEquiv.lean#L397-L401)) |

### Computability and separations

These statements concern the standard natural numbers $`\mathbb N`$. An exact-two solution to $`c:\mathbb N\to\lbrace0,1\rbrace`$ is an infinite $`H\subseteq\mathbb N_{\gt 0}`$ on whose sums of two distinct elements $`c`$ is constant. The [computability definitions](#computability-and-null-classes) specify the measure and relative DNC condition.

| Statement | Lean declaration |
| --- | --- |
| There is a computable $`c:\mathbb N\to\lbrace0,1\rbrace`$ such that the set of oracles $`X\in2^{\mathbb N}`$ computing an exact-two solution to $`c`$ has fair-coin measure zero. | `BoundedHindman.Separation.exists_computable_null_exactTwo_instance` |
| There is an omega-model $`(\mathbb N,\mathcal S)\models\mathsf{RCA}_0+\mathsf{RRT}^{2}_{2}+\neg\mathsf{HT}^{=2}_{2}`$. A computable coloring coded in $`\mathcal S`$ has no exact-two solution in $`\mathcal S`$. | `BoundedHindman.Separation.exists_omegaModel_RRTTwo_not_HTExactTwo`; `BoundedHindman.Separation.exists_countermodel_with_computable_instance` |
| There are a computable $`c:\mathbb N\to\lbrace0,1\rbrace`$, a set $`A\subseteq\mathbb N`$, and a total $`g:\mathbb N\to\mathbb N`$ such that $`g`$ is DNC relative to $`\varnothing'`$ and $`g\le_T A`$, while no set $`H\subseteq\mathbb N`$ with $`H\le_T A`$ is an exact-two solution to $`c`$. | `BoundedHindman.Separation.exists_dnc_degree_missing_computable_instance` |
| For $`Z\subseteq\mathbb N`$, if $`f:[\mathbb N]^2\to\mathbb N`$ is a $`Z`$-computable coloring with each color used at most twice, and $`g:\mathbb N\to\mathbb N`$ is DNC relative to $`Z'`$, then $`Z`$ and $`g`$ compute an infinite set on whose pairs $`f`$ is injective. | `BoundedHindman.Separation.exists_rainbow_computableIn` |

Joseph S. Miller's unpublished theorem identifies $`\mathsf{RRT}^{2}_{2}`$, over $`\mathsf{RCA}_0`$, with the existence, for every set $`Z`$, of a function DNC relative to $`Z'`$ [CDHJSW19, §4](#references). The last row formalizes the direction from DNC functions to rainbows as a relativized computability theorem over $`\mathbb N`$.

## Notation and principles

For a model $`(M,\mathcal S)`$, number variables range over $`M`$ and set variables over $`\mathcal S\subseteq\mathcal P(M)`$. An unbounded set $`H\subseteq M`$ satisfies: for every $`b\in M`$, there is $`x\in H`$ with $`b\lt x`$. This is the meaning of an infinite solution in the model. Write $`[M]^2`$ for pairs $`\lbrace x,y\rbrace`$ with $`x,y\in M`$ and $`x\lt y`$.

For $`H\subseteq M_{\gt 0}`$, put

```math
\mathrm{FS}^{=2}(H)=\lbrace x+y\mid x,y\in H,\ x\lt y\rbrace,
```

```math
\mathrm{FS}^{\le2}(H)=H\cup\mathrm{FS}^{=2}(H).
```

| Notation | Meaning in $`(M,\mathcal S)`$ |
| --- | --- |
| $`\mathsf{RCA}_0`$ | $`\Delta^{0}_{1}`$ comprehension and $`\Sigma^{0}_{1}`$ induction, with number and set parameters. |
| $`\mathsf{ACA}_0`$ | $`\mathsf{RCA}_0`$ together with arithmetical comprehension. |
| $`\mathsf{HT}^{\le2}_{2}`$ (bounded Hindman principle for at most two summands and two colors) | Every coded coloring $`c:M\to\lbrace0,1\rbrace`$ has an unbounded $`H\in\mathcal S`$, with $`H\subseteq M_{\gt 0}`$, such that $`c`$ is constant on $`\mathrm{FS}^{\le2}(H)`$. The singleton and pair sums have one common color. |
| $`\mathsf{HT}^{=2}_{2}`$ (bounded Hindman principle for exactly two summands and two colors) | Every coded coloring $`c:M\to\lbrace0,1\rbrace`$ has an unbounded $`H\in\mathcal S`$, with $`H\subseteq M_{\gt 0}`$, such that $`c`$ is constant on $`\mathrm{FS}^{=2}(H)`$. |
| $`\mathsf D^{2}_{2}`$ (the $`\Delta^{0}_{2}`$ infinite-subset principle) | Every coded stable array $`f:M^2\to\lbrace0,1\rbrace`$ has an unbounded $`G\in\mathcal S`$ on which the limiting value is constant. Over $`\mathsf{RCA}_0`$, equivalently, for every $`\Delta^{0}_{2}`$-definable $`A\subseteq M`$, some unbounded $`G\in\mathcal S`$ satisfies $`G\subseteq A`$ or $`G\subseteq M\setminus A`$. |
| $`\mathsf{SRT}^{2}_{2}`$ (stable Ramsey theorem for pairs and two colors) | Every coded stable coloring $`f:[M]^2\to\lbrace0,1\rbrace`$ has an unbounded $`H\in\mathcal S`$ such that $`f`$ is constant on $`[H]^2`$. |
| $`\mathsf{RRT}^{2}_{2}`$ (rainbow Ramsey theorem for pairs with color multiplicity at most two) | Every coded coloring $`f:[M]^2\to M`$ with each color used on at most two pairs has an unbounded $`H\in\mathcal S`$ such that $`f`$ is injective on $`[H]^2`$. |
| $`\mathsf{RT}^{1}_{\lt \infty}`$ (infinite pigeonhole principle) | For every $`k\in M`$ with $`k\gt 0`$, every coded coloring $`c:M\to[0,k)_M`$ has an unbounded color class. Here $`[0,k)_M=\lbrace i\in M\mid i\lt k\rbrace`$. |
| $`\mathsf B\Sigma^{0}_{2}`$ ($`\Sigma^{0}_{2}`$ bounding) | The full bounding scheme for $`\Sigma^{0}_{2}`$ formulas with number and set parameters, as specified below. |

The Hindman principles use distinct positive elements. For the exact-two principle, see [DJSW17, §4](#references) and [CDHJSW19](#references). In $`\mathsf{RRT}^{2}_{2}`$, the subscript bounds the number of pairs receiving a given color; the coloring may use arbitrarily many colors.

### Stable colorings and definable subsets

An array $`f:M^2\to\lbrace0,1\rbrace`$ is stable when, for every $`x\in M`$, there are $`e\in\lbrace0,1\rbrace`$ and $`t\in M`$ such that $`f(x,s)=e`$ for all $`s\in M`$ with $`s\geq t`$. The value $`e`$ and the stage $`t`$ may depend on $`x`$.

The conclusion of $`\mathsf D^{2}_{2}`$ gives one $`e\in\lbrace0,1\rbrace`$ and an unbounded $`G\in\mathcal S`$ such that

```math
\forall x\in G\;\exists t\in M\;\forall s\in M\;
\bigl(s\geq t\Longrightarrow f(x,s)=e\bigr).
```

For a pair coloring, stability concerns $`f(x,y)`$ as $`y\gt x`$ increases. The equivalence with the array formulation is `BoundedHindman.modelsSRTTwo_iff_pair_formulation`.

A set $`A\subseteq M`$ is $`\Delta^{0}_{2}`$-definable here when there are $`\Sigma^{0}_{2}`$ formulas $`\varphi(x,\bar p,\bar Z)`$ and $`\psi(x,\bar p,\bar Z)`$, with finite tuples $`\bar p`$ from $`M`$ and $`\bar Z`$ from $`\mathcal S`$, such that, for every $`x\in M`$,

```math
x\in A\quad\Longleftrightarrow\quad
(M,\mathcal S)\models\varphi(x,\bar p,\bar Z),
```

```math
x\notin A\quad\Longleftrightarrow\quad
(M,\mathcal S)\models\psi(x,\bar p,\bar Z).
```

The set $`A`$ need not itself belong to $`\mathcal S`$. The infinite-subset principle requires the unbounded subset $`G`$ to belong to $`\mathcal S`$. For $`(M,\mathcal S)\models\mathsf{RCA}_0`$, the existence of a coded stable approximation to such complementary definitions is proved in `BoundedHindman.exists_stable_approximation_of_complementary_sigmaTwo`.

### Bounding

For a $`\Sigma^{0}_{2}`$ formula $`\varphi(x,y,\bar p,\bar Z)`$, number parameters $`\bar p`$ from $`M`$, set parameters $`\bar Z`$ from $`\mathcal S`$, and $`a\in M`$, the premise is

```math
\forall x\lt a\;\exists y\in M\;
\varphi(x,y,\bar p,\bar Z).
```

The conclusion supplies one $`b\in M`$ such that

```math
\forall x\lt a\;\exists y\lt b\;
\varphi(x,y,\bar p,\bar Z).
```

The formulas are evaluated in $`(M,\mathcal S)`$. Both $`a`$ and $`b`$ may be nonstandard. The proof obtains this scheme from $`\mathsf D^{2}_{2}`$ through $`\mathsf{RT}^{1}_{\lt \infty}`$.

## Model conventions

The arithmetic language has $`0,1,+,\cdot,x\mapsto2^x,\leq`$ and set membership. Arithmetical formulas have only number quantifiers, no set quantifiers, and may use number and set parameters. For $`m\in\mathbb N`$, the Lean classes $`\Sigma^{0}_{m}`$ and $`\Pi^{0}_{m}`$ are strictly prenex over bounded matrices. They are not defined by closing a prenex class under additional bounded quantifiers.

Colorings, arrays, and functions are represented by sets in $`\mathcal S`$ using fixed numerical coding. In the general-model definitions, the Cantor pairing function for $`x,s\in M`$ is

```math
\langle x,s\rangle=\frac{(x+s)(x+s+1)}{2}+s.
```

Division is computed in $`M`$. For a binary coloring $`c:M\to\lbrace0,1\rbrace`$, its code is $`\lbrace x\in M\mid c(x)=1\rbrace`$. For a binary array $`f:M^2\to\lbrace0,1\rbrace`$, its code is $`\lbrace\langle x,s\rangle\mid x,s\in M,\ f(x,s)=1\rbrace`$. A function $`c:M\to M`$, including a coloring for $`\mathsf{RT}^{1}_{\lt\infty}`$, is coded when its graph $`\lbrace\langle x,c(x)\rangle\mid x\in M\rbrace`$ belongs to $`\mathcal S`$.

The implication theorems quantify over arbitrary $`(M,\mathcal S)`$. The separation modules use Mathlib's `Nat.pair` for pair colorings and function graphs. Their first-order part is $`\mathbb N`$: `ModelsRRTTwo` and `ModelsHTExactTwo` formalize the corresponding principles for omega-models. The countermodel satisfies the rainbow principle for every coloring coded in its second-order part, while one computable exact-two coloring has no solution there.

## Computability and null classes

For $`c:\mathbb N\to\lbrace0,1\rbrace`$, let $`\mathcal C_c`$ be the set of $`X\in2^{\mathbb N}`$ that compute an exact-two solution to $`c`$. Computing a solution $`H\subseteq\mathbb N`$ means computing its characteristic function, equivalently $`H\le_T X`$.

The null-instance theorem produces one computable $`c`$ such that

```math
\mu(\mathcal C_c)=0,
```

where $`\mu`$ is the fair-coin product measure on $`2^{\mathbb N}`$. Thus almost every oracle computes no solution to that same coloring.

For $`Z\subseteq\mathbb N`$, fix the effective enumeration $`(\Phi_e^Z)_{e\in\mathbb N}`$ of partial oracle-computable functions used by the computability library. A total function $`g:\mathbb N\to\mathbb N`$ is diagonally noncomputable (DNC) relative to $`Z`$ when, for every $`e\in\mathbb N`$,

```math
\Phi_e^Z(e)\downarrow
\quad\Longrightarrow\quad
g(e)\ne\Phi_e^Z(e).
```

The notation $`Z'`$ denotes the Turing jump; $`\varnothing'`$ is the halting set. For a function $`g`$ and a set $`A\subseteq\mathbb N`$, $`g\le_T A`$ means that $`A`$ computes the values of $`g`$.

The degree counterexample gives one $`A`$ computing a function DNC relative to $`\varnothing'`$ while computing no exact-two solution to a fixed computable coloring. The relative rainbow theorem, with $`Z=\varnothing`$, says that if $`f:[\mathbb N]^2\to\mathbb N`$ is computable and uses each color at most twice, every total $`g:\mathbb N\to\mathbb N`$ that is DNC relative to $`\varnothing'`$ computes an infinite set $`R\subseteq\mathbb N`$ on whose pairs $`f`$ is injective.

## Build and verify

Install Git, Python 3.11 or later, and Lean through [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 scripts/bootstrap.py
lake build
lake env lean scripts/Check.lean
```

The bootstrap fetches the pinned dependencies, checks the recorded hashes of the selected dependency files, and downloads the required Mathlib cache before compiling the remaining dependencies. Initial setup requires internet access. To compile the dependencies without downloading the cache, use `python3 scripts/bootstrap.py --skip-cache` in place of the bootstrap command above. See [build options](BUILD.md) and [dependency attribution](dependencies/ATTRIBUTION.md).

The build checks all mathematical modules and treats warnings, including unfinished-proof warnings, as errors. The final command prints the transitive axiom dependencies of the main results and selected supporting lemmas. Inspect the printed lists: the permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

To use the complete development, import the root module:

```lean
import Bounded_Hindman
```

The root module imports four entry points: the [lower-bound module](Bounded_Hindman/Reduction.lean), [bounding and stable Ramsey module](Bounded_Hindman/BoundingAndStableRamsey.lean), [upper-bound module](Bounded_Hindman/UpperBound.lean), and [separation module](Bounded_Hindman/Separation.lean). More specific proof locations are:

| Result | Module |
| --- | --- |
| Coded stable approximation to complementary $`\Sigma^{0}_{2}`$ definitions | [DTwoApproximation.lean](Bounded_Hindman/DTwoApproximation.lean) |
| $`\mathsf D^{2}_{2}`$–$`\Delta^{0}_{2}`$-subset equivalence | [DTwoFormulations.lean](Bounded_Hindman/DTwoFormulations.lean) |
\mathsf D^{2}_{2}`$ | [DTwoBounding.lean](Bounded_Hindman/DTwoBounding.lean) |
| Computable null instance for the exact-two Hindman principle | [SeparationNullInstance.lean](Bounded_Hindman/SeparationNullInstance.lean) |
| Relative theorem computing rainbows from DNC functions | [SeparationRainbow.lean](Bounded_Hindman/SeparationRainbow.lean) |

## References

- **BDDSV24.** Heidi Benham, Andrew DeLapo, Damir D. Dzhafarov, Reed Solomon, and Java Darleen Villano. *The Ginsburg–Sands theorem and computability theory*. Advances in Mathematics **444**, Article 109618, 2024. [DOI](https://doi.org/10.1016/j.aim.2024.109618) · [Author copy](https://www.damirdzhafarov.com/papers/ginsburgsands.pdf).
- **CJS01.** Peter A. Cholak, Carl G. Jockusch Jr., and Theodore A. Slaman. *On the strength of Ramsey’s theorem for pairs*. The Journal of Symbolic Logic **66**(1), 1–55, 2001. [DOI](https://doi.org/10.2307/2694910) · [Author copy](https://math.berkeley.edu/~slaman/papers/cjs.pdf).
- **CLY10.** C. T. Chong, Steffen Lempp, and Yue Yang. *On the role of the collection principle for $`\Sigma^0_2`$-formulas in second-order reverse mathematics*. Proceedings of the American Mathematical Society **138**(3), 1093–1100, 2010. [DOI](https://doi.org/10.1090/S0002-9939-09-10115-6) · [Author copy](https://people.math.wisc.edu/~slempp/papers/PART.pdf).
- **CDHJSW19.** Barbara F. Csima, Damir D. Dzhafarov, Denis R. Hirschfeldt, Carl G. Jockusch Jr., Reed Solomon, and Linda Brown Westrick. *The reverse mathematics of Hindman's theorem for sums of exactly two elements*. Computability **8**(3–4), 253–263, 2019. [DOI](https://doi.org/10.3233/COM-180094) · [Preprint](https://arxiv.org/abs/1804.09809).
- **DJSW17.** Damir D. Dzhafarov, Carl G. Jockusch Jr., Reed Solomon, and Linda Brown Westrick. *Effectiveness of Hindman’s Theorem for Bounded Sums*. In *Computability and Complexity*, Lecture Notes in Computer Science **10010**, 134–142, Springer, 2017. [DOI](https://doi.org/10.1007/978-3-319-50062-1_11) · [Author copy](https://lindawestrick.com/papers/hindman.pdf).
- **Hirst87.** Jeffry L. Hirst. *Combinatorics in Subsystems of Second Order Arithmetic*. PhD thesis, The Pennsylvania State University, 1987. [Author copy](https://www.appstate.edu/~hirstjl/bib/pdf/jhthesis.pdf).
