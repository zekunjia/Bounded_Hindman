import Bounded_Hindman.ModelPrinciples

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace DTwoBounding

theorem bounded_image_has_min (hRCA : ModelsRCA0 M S)
    (A : Set M) (hA : A ∈ S) (hne : A.Nonempty)
    (f : M → M) (hf : IsCodedFun M S f) (B : M)
    (hbound : ∀ x ∈ A, f x < B) :
    ∃ x ∈ A, ∀ y ∈ A, f x ≤ f y := by
  obtain ⟨D, hD⟩ := bounded_image_anchors hRCA A hA f hf B hbound
  let ψ : L2Formula 2 2 := .bdExLt (.var 0)
    (.and (.mem 0 (.var 2)) (mPairMemFormula 1 (.var 2) (.var 1)))
  have hψ : ψ.IsSigma0 :=
    .bdExLt _ (.and (.mem _ _) (isSigma0_mPairMemFormula _ _ _))
  have hP : ∀ j : Fin 2, (![A, codedGraph f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hA
    · exact hf
  have hev (a : M) : ψ.Holds (Fin.snoc ![D] a) ![A, codedGraph f] ↔
      ∃ x < D, x ∈ A ∧ f x = a := by
    simp only [ψ, L2Formula.holds_bdExLt, L2Formula.holds_and, L2Formula.holds_mem,
      holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ pair_mem_codedGraph_iff hRCA.1.1 f x a
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨z₀, hz₀D, hz₀A, hfz₀⟩ := hD x₀ hx₀
  obtain ⟨a, hψa, hmin⟩ := exists_least_sigma0 hRCA.1.1 ψ hψ ![D]
    ![A, codedGraph f] hP ⟨f x₀, (hev _).mpr ⟨z₀, hz₀D, hz₀A, hfz₀⟩⟩
  obtain ⟨x, _, hxA, hfx⟩ := (hev a).mp hψa
  refine ⟨x, hxA, fun y hy ↦ ?_⟩
  by_contra hlt
  have hya : f y < a := by simpa only [hfx] using not_le.mp hlt
  obtain ⟨z, hzD, hzA, hfz⟩ := hD y hy
  exact hmin (f y) hya ((hev _).mpr ⟨z, hzD, hzA, hfz⟩)

noncomputable def comparisonArray (P : M → M) (a s : M) : Bool := decide (P a < P s)

@[simp] theorem comparisonArray_eq_true (P : M → M) (a s : M) :
    comparisonArray P a s = true ↔ P a < P s := by
  simp [comparisonArray]

theorem comparisonArray_mem (hRCA : ModelsRCA0 M S)
    (P : M → M) (hP : IsCodedFun M S P) (B : M) (hB : ∀ a, P a < B) :
    arraySet (comparisonArray P) ∈ S := by
  let φ : L2Formula 2 1 := .bdExLe (.var 1) (.bdExLe (.var 1)
    (.bdExLt (.var 0) (.bdExLt (.var 0)
      (.and (mPairEqFormula (.var 2) (.var 3) (.var 1))
        (.and (mPairMemFormula 0 (.var 2) (.var 4))
          (.and (mPairMemFormula 0 (.var 3) (.var 5)) (.lt (.var 4) (.var 5))))))))
  have hφ : φ.IsSigma0 := .bdExLe _ (.bdExLe _ (.bdExLt _ (.bdExLt _
    (.and (isSigma0_mPairEqFormula _ _ _)
      (.and (isSigma0_mPairMemFormula _ _ _)
        (.and (isSigma0_mPairMemFormula _ _ _) (.lt _ _)))))))
  have hsets : ∀ j : Fin 1, (![codedGraph P] : Fin 1 → Set M) j ∈ S := by
    intro j
    fin_cases j
    exact hP
  have hev (p : M) : φ.Holds (Fin.snoc ![B] p) ![codedGraph P] ↔
      p ∈ arraySet (comparisonArray P) := by
    simp only [φ, L2Formula.holds_bdExLe, L2Formula.holds_bdExLt,
      L2Formula.holds_and, holds_mPairEqFormula_iff hRCA.1.1,
      holds_mPairMemFormula_iff hRCA.1.1, L2Formula.holds_lt, L2Term.eval_var]
    change (∃ a ≤ p, ∃ s ≤ p, ∃ u < B, ∃ v < B,
      mPair a s = p ∧ mPair a u ∈ codedGraph P ∧ mPair s v ∈ codedGraph P ∧ u < v) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1]
    constructor
    · rintro ⟨a, _, s, _, u, _, v, _, hpair, hu, hv, huv⟩
      subst p
      rw [pair_mem_arraySet_iff hRCA.1.1, comparisonArray_eq_true, hu, hv]
      exact huv
    · intro h
      have hu : mUnpair1 p ≤ p :=
        (le_mPair_left hRCA.1.1 _ _).trans_eq (mPair_mUnpair hRCA.1.1 p)
      have hv : mUnpair2 p ≤ p :=
        (le_mPair_right hRCA.1.1 _ _).trans_eq (mPair_mUnpair hRCA.1.1 p)
      exact ⟨mUnpair1 p, hu, mUnpair2 p, hv, P (mUnpair1 p), hB _,
        P (mUnpair2 p), hB _, mPair_mUnpair hRCA.1.1 p, rfl, rfl,
        (comparisonArray_eq_true _ _ _).mp h⟩
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 φ hφ ![B]
    ![codedGraph P] hsets
  convert hc using 1
  ext p
  exact (hev p).symm

def StrictComparisonStable (P : M → M) : Prop :=
  ∀ a : M,
    (∃ T : M, ∀ s : M, T ≤ s → P a < P s) ∨
    (∃ T : M, ∀ s : M, T ≤ s → P s < P a)

theorem comparisonArray_stable {P : M → M} (hP : StrictComparisonStable P) :
    Stable (comparisonArray P) := by
  intro a
  rcases hP a with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact ⟨true, T, fun s hs ↦ (comparisonArray_eq_true _ _ _).mpr (hT s hs)⟩
  · refine ⟨false, T, fun s hs ↦ ?_⟩
    simp [comparisonArray, not_lt_of_gt (hT s hs)]

theorem no_bounded_strict_comparison_sequence
    (hRCA : ModelsRCA0 M S) (hD : ModelsDTwo M S)
    (P : M → M) (hP : IsCodedFun M S P) (B : M) (hB : ∀ a, P a < B)
    (hstrict : StrictComparisonStable P) : False := by
  obtain ⟨G, hG, hGu, e, hlim⟩ := hD (comparisonArray P)
    (comparisonArray_mem hRCA P hP B hB) (comparisonArray_stable hstrict)
  have hne : G.Nonempty := by obtain ⟨x, hx, _⟩ := hGu 0; exact ⟨x, hx⟩
  cases e with
  | true =>
    obtain ⟨a, ha, hmax⟩ := bounded_image_has_max hRCA G hG hne P hP B (fun x _ ↦ hB x)
    obtain ⟨T, hT⟩ := hlim a ha
    obtain ⟨s, hs, hTs⟩ := hGu T
    exact (not_lt_of_ge (hmax s hs))
      ((comparisonArray_eq_true _ _ _).mp (hT s (le_of_lt hTs)))
  | false =>
    obtain ⟨a, ha, hmin⟩ := bounded_image_has_min hRCA G hG hne P hP B (fun x _ ↦ hB x)
    obtain ⟨T, hT⟩ := hlim a ha
    rcases hstrict a with ⟨U, hU⟩ | ⟨U, hU⟩
    · have hfalse := hT (max T U) (le_max_left _ _)
      have htrue := (comparisonArray_eq_true P a (max T U)).mpr (hU _ (le_max_right _ _))
      rw [hfalse] at htrue
      cases htrue
    · obtain ⟨s, hs, hUs⟩ := hGu U
      exact (not_lt_of_ge (hmin s hs)) (hU s (le_of_lt hUs))

end DTwoBounding

end BoundedHindman
