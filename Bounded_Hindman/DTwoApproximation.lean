/-
The declarations `packedFormula`, `isSigma0_packedFormula`, and
`holds_packedFormula_iff` are adapted from the formula construction and proof
in the existential case of the public theorem `exists_single_ex_of_isSigma1`
in PaperLib/Logic/ReverseMathematics/WeakArithmetic.lean, from
google-deepmind/formal-papers, revision
91adefe6461210c45db016e24d90cbff62062886, licensed under Apache-2.0.

The local adaptation extracts the formula and its Sigma_0 proof as separate
declarations and gives the formula's semantics at a fixed pair code using
`ExpArith.mUnpair1` and `ExpArith.mUnpair2`.
See dependencies/ATTRIBUTION.md for attribution and
dependencies/licenses/Apache-2.0.txt for a copy of the upstream license.
-/

import Bounded_Hindman.ModelPrinciples

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace DTwoApproximation

def packedFormula {m k : ℕ} (φ : L2Formula (m + 2) k) : L2Formula (m + 1) k :=
  let ρ : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
  .bdExLe (.var (Fin.last m))
    (.bdExLe (.var (Fin.last m).castSucc)
      (.and (ExpArith.mPairEqFormula (.var (Fin.last (m + 1)).castSucc)
        (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc))
        (φ.renameVars ρ)))

theorem isSigma0_packedFormula {m k : ℕ} {φ : L2Formula (m + 2) k}
    (hφ : φ.IsSigma0) : (packedFormula φ).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
    (hφ.renameVars _)))

theorem holds_packedFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (φ : L2Formula (m + 2) k)
    (v : Fin m → M) (P : Fin k → Set M) (p : M) :
    (packedFormula φ).Holds (Fin.snoc v p) P ↔
      φ.Holds (Fin.snoc (Fin.snoc v (ExpArith.mUnpair1 p))
        (ExpArith.mUnpair2 p)) P := by
  let ρ : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
  have hvec (a b : M) : (Fin.snoc (Fin.snoc (Fin.snoc v p) a) b) ∘ ρ =
      Fin.snoc (Fin.snoc v a) b := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [ρ]
    | cast i => cases i using Fin.lastCases <;> simp [ρ]
  simp only [packedFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ a ≤ p, ∃ b ≤ p, ExpArith.mPair a b = p ∧
    φ.Holds ((Fin.snoc (Fin.snoc (Fin.snoc v p) a) b) ∘ ρ) P) ↔ _
  simp only [hvec]
  constructor
  · rintro ⟨a, _, b, _, hab, h⟩
    simpa only [← hab, ExpArith.mUnpair1_mPair hI0,
      ExpArith.mUnpair2_mPair hI0] using h
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := ExpArith.exists_mPair_eq hI0 p
    refine ⟨a, ha, b, hb, hab, ?_⟩
    simpa only [← hab, ExpArith.mUnpair1_mPair hI0,
      ExpArith.mUnpair2_mPair hI0] using h

theorem arraySet_decide_formula_mem (hRCA : ModelsRCA0 M S)
    {m k : ℕ} (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (P : Fin k → Set M) (hP : ∀ j, P j ∈ S) :
    arraySet (fun a s : M ↦ @decide (φ.Holds (Fin.snoc (Fin.snoc v a) s) P)
      (Classical.propDecidable _)) ∈ S := by
  classical
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 (packedFormula φ)
    (isSigma0_packedFormula hφ) v P hP
  convert hc using 1
  ext p
  simp only [arraySet, Set.mem_ofPred_eq, decide_eq_true_eq,
    holds_packedFormula_iff hRCA.1.1]

def stageFormula {m k : ℕ} (α β : L2Formula (m + 3) k) : L2Formula (m + 2) k :=
  let ρα : Fin (m + 3) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (fun i : Fin (m + 1) ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
  let ρβ : Fin (m + 3) → Fin (m + 5) :=
    Fin.snoc (Fin.snoc (fun i : Fin (m + 1) ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 3)).castSucc) (Fin.last (m + 4))
  .bdExLe (.var (Fin.last (m + 1)))
    (.and (.bdAllLe (.var (Fin.last (m + 1)).castSucc) (α.renameVars ρα))
      (.bdAllLe (.var (Fin.last (m + 2)))
        (.bdExLe (.var (Fin.last (m + 1)).castSucc.castSucc) (β.renameVars ρβ).not)))

theorem isSigma0_stageFormula {m k : ℕ} {α β : L2Formula (m + 3) k}
    (hα : α.IsSigma0) (hβ : β.IsSigma0) : (stageFormula α β).IsSigma0 :=
  .bdExLe _ (.and (.bdAllLe _ (hα.renameVars _))
    (.bdAllLe _ (.bdExLe _ (hβ.renameVars _).not)))

theorem holds_stageFormula_iff {m k : ℕ} (α β : L2Formula (m + 3) k)
    (v : Fin m → M) (P : Fin k → Set M) (a s : M) :
    (stageFormula α β).Holds (Fin.snoc (Fin.snoc v a) s) P ↔
      ∃ u ≤ s,
        (∀ t ≤ s, α.Holds (Fin.snoc (Fin.snoc (Fin.snoc v a) u) t) P) ∧
        ∀ z ≤ u, ∃ t ≤ s, ¬ β.Holds (Fin.snoc (Fin.snoc (Fin.snoc v a) z) t) P := by
  let ρα : Fin (m + 3) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (fun i : Fin (m + 1) ↦ i.castSucc.castSucc.castSucc)
      (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
  let ρβ : Fin (m + 3) → Fin (m + 5) :=
    Fin.snoc (Fin.snoc (fun i : Fin (m + 1) ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 3)).castSucc) (Fin.last (m + 4))
  have hαvec (u t : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) s) u) t) ∘ ρα =
        Fin.snoc (Fin.snoc (Fin.snoc v a) u) t := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [ρα]
    | cast i => cases i using Fin.lastCases <;> simp [ρα]
  have hβvec (u z t : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) s) u) z) t) ∘ ρβ =
        Fin.snoc (Fin.snoc (Fin.snoc v a) z) t := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [ρβ]
    | cast i => cases i using Fin.lastCases <;> simp [ρβ]
  simp only [stageFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    L2Formula.holds_bdAllLe, L2Formula.holds_not, L2Formula.holds_renameVars,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ u ≤ s,
    (∀ t ≤ s, α.Holds ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) s) u) t) ∘ ρα) P) ∧
    ∀ z ≤ u, ∃ t ≤ s,
      ¬ β.Holds ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) s) u) z) t) ∘ ρβ) P) ↔ _
  simp only [hαvec, hβvec]

end DTwoApproximation

theorem exists_stable_approximation_of_complementary_sigmaTwo
    (hRCA : ModelsRCA0 M S) {m k : ℕ}
    (φ ψ : L2Formula (m + 1) k) (hφ : φ.IsSigma 2) (hψ : ψ.IsSigma 2)
    (v : Fin m → M) (P : Fin k → Set M) (hP : ∀ j, P j ∈ S)
    (hcomp : ∀ a : M, φ.Holds (Fin.snoc v a) P ↔ ¬ ψ.Holds (Fin.snoc v a) P) :
    ∃ f : M → M → Bool, arraySet f ∈ S ∧ Stable f ∧
      ∀ a : M, ∃ t : M, ∀ s : M, t ≤ s →
        (f a s = true ↔ φ.Holds (Fin.snoc v a) P) := by
  classical
  obtain ⟨α, hα, hαiff⟩ := exists_ex_all_of_isSigma2 hRCA.1.1 hφ
  obtain ⟨β, hβ, hβiff⟩ := exists_ex_all_of_isSigma2 hRCA.1.1 hψ
  let f : M → M → Bool := fun a s ↦ decide
    ((DTwoApproximation.stageFormula α β).Holds (Fin.snoc (Fin.snoc v a) s) P)
  have hf : arraySet f ∈ S := DTwoApproximation.arraySet_decide_formula_mem
    hRCA _ (DTwoApproximation.isSigma0_stageFormula hα hβ) v P hP
  have htrue (a : M) (ha : φ.Holds (Fin.snoc v a) P) :
      ∃ t : M, ∀ s : M, t ≤ s → f a s = true := by
    obtain ⟨u, hu⟩ := (hαiff (Fin.snoc v a) P).mp ha
    have hbad (z : M) : ∃ t : M,
        ¬ β.Holds (Fin.snoc (Fin.snoc (Fin.snoc v a) z) t) P := by
      by_contra hn
      push Not at hn
      exact ((hcomp a).mp ha) ((hβiff (Fin.snoc v a) P).mpr ⟨z, hn⟩)
    obtain ⟨B, hB⟩ := exists_bounded_witnesses_sigma0 hRCA β.not hβ.not
      (Fin.snoc v a) P hP (u + 1)
    simp only [L2Formula.holds_not] at hB
    refine ⟨max u B, fun s hs ↦ ?_⟩
    change decide _ = true
    apply decide_eq_true_eq.mpr
    apply (DTwoApproximation.holds_stageFormula_iff α β v P a s).mpr
    refine ⟨u, (le_max_left _ _).trans hs, fun t _ ↦ hu t, fun z hz ↦ ?_⟩
    obtain ⟨t, htB, ht⟩ := hB z (ExpArith.lt_add_one_iff.mpr hz) (hbad z)
    exact ⟨t, (le_of_lt htB).trans ((le_max_right _ _).trans hs), ht⟩
  have hfalse (a : M) (ha : ψ.Holds (Fin.snoc v a) P) :
      ∃ t : M, ∀ s : M, t ≤ s → f a s = false := by
    obtain ⟨u, hu⟩ := (hβiff (Fin.snoc v a) P).mp ha
    have hbad (z : M) : ∃ t : M,
        ¬ α.Holds (Fin.snoc (Fin.snoc (Fin.snoc v a) z) t) P := by
      by_contra hn
      push Not at hn
      exact ((hcomp a).mp ((hαiff (Fin.snoc v a) P).mpr ⟨z, hn⟩)) ha
    obtain ⟨B, hB⟩ := exists_bounded_witnesses_sigma0 hRCA α.not hα.not
      (Fin.snoc v a) P hP (u + 1)
    simp only [L2Formula.holds_not] at hB
    refine ⟨B, fun s hs ↦ Bool.eq_false_iff.mpr ?_⟩
    intro hfs
    have hstage : (DTwoApproximation.stageFormula α β).Holds
        (Fin.snoc (Fin.snoc v a) s) P := decide_eq_true_eq.mp hfs
    obtain ⟨z, _, hzα, hzβ⟩ :=
      (DTwoApproximation.holds_stageFormula_iff α β v P a s).mp hstage
    rcases le_total z u with hzu | huz
    · obtain ⟨t, htB, ht⟩ := hB z (ExpArith.lt_add_one_iff.mpr hzu) (hbad z)
      exact ht (hzα t ((le_of_lt htB).trans hs))
    · obtain ⟨t, _, ht⟩ := hzβ u huz
      exact ht (hu t)
  have hstable : Stable f := by
    intro a
    by_cases ha : φ.Holds (Fin.snoc v a) P
    · obtain ⟨t, ht⟩ := htrue a ha
      exact ⟨true, t, ht⟩
    · have hb : ψ.Holds (Fin.snoc v a) P := by
        by_contra hn
        exact ha ((hcomp a).mpr hn)
      obtain ⟨t, ht⟩ := hfalse a hb
      exact ⟨false, t, ht⟩
  refine ⟨f, hf, hstable, fun a ↦ ?_⟩
  by_cases ha : φ.Holds (Fin.snoc v a) P
  · obtain ⟨t, ht⟩ := htrue a ha
    exact ⟨t, fun s hs ↦ ⟨fun _ ↦ ha, fun _ ↦ ht s hs⟩⟩
  · have hb : ψ.Holds (Fin.snoc v a) P := by
      by_contra hn
      exact ha ((hcomp a).mpr hn)
    obtain ⟨t, ht⟩ := hfalse a hb
    refine ⟨t, fun s hs ↦ ?_⟩
    simp only [ht s hs, Bool.false_eq_true, false_iff]
    exact ha

theorem modelsDTwo_subset_of_complementary_sigmaTwo
    (hRCA : ModelsRCA0 M S) (hD : ModelsDTwo M S) {m k : ℕ}
    (φ ψ : L2Formula (m + 1) k) (hφ : φ.IsSigma 2) (hψ : ψ.IsSigma 2)
    (v : Fin m → M) (P : Fin k → Set M) (hP : ∀ j, P j ∈ S)
    (hcomp : ∀ a : M, φ.Holds (Fin.snoc v a) P ↔ ¬ ψ.Holds (Fin.snoc v a) P) :
    ∃ G ∈ S, Unbounded G ∧
      ((∀ a ∈ G, φ.Holds (Fin.snoc v a) P) ∨
        (∀ a ∈ G, ψ.Holds (Fin.snoc v a) P)) := by
  obtain ⟨f, hf, hstable, hlim⟩ :=
    exists_stable_approximation_of_complementary_sigmaTwo hRCA φ ψ hφ hψ v P hP hcomp
  obtain ⟨G, hG, hU, e, he⟩ := hD f hf hstable
  refine ⟨G, hG, hU, ?_⟩
  cases e with
  | true =>
    left
    intro a ha
    obtain ⟨t, ht⟩ := he a ha
    obtain ⟨u, hu⟩ := hlim a
    exact (hu (max t u) (le_max_right _ _)).mp (ht _ (le_max_left _ _))
  | false =>
    right
    intro a ha
    obtain ⟨t, ht⟩ := he a ha
    obtain ⟨u, hu⟩ := hlim a
    by_contra hn
    have hA := (hcomp a).mpr hn
    have htrue := (hu (max t u) (le_max_right _ _)).mpr hA
    rw [ht _ (le_max_left _ _)] at htrue
    exact Bool.false_ne_true htrue

end BoundedHindman
