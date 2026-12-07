import Bounded_Hindman.DTwoBoundingCore
import Bounded_Hindman.DTwoLatest
import Bounded_Hindman.DTwoSuffix

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem IsKeyPermutation.key_le_first {key : M → M → M} {k w s P : M}
    (h : IsKeyPermutation key k w s P) {i : M} (hi : i < k) :
    key i s ≤ key (seqAt w P 0) s := by
  obtain ⟨j, hj, hji⟩ := h.onto i hi
  by_cases hj0 : j = 0
  · have hzero : seqAt w P 0 = i := by simpa only [hj0] using hji
    rw [hzero]
  · have hpos : 0 < j := lt_of_le_of_ne zero_le (Ne.symm hj0)
    have hlt := h.descending 0 j hpos hj
    simpa only [hji] using hlt.le

theorem strictComparisonStable_of_key_permutations
    (hI0 : ModelsISigma 0 M S) {k w : M}
    (D : BoundedKeyApproximation M S k) (P : M → M)
    (hP : ∀ s, IsKeyPermutation D.key k w s (P s)) :
    StrictComparisonStable P := by
  have hk : 0 < k := by
    obtain ⟨s, i, hi, _⟩ := D.unbounded 0
    exact lt_of_le_of_lt zero_le hi
  intro a
  let i := seqAt w (P a) 0
  have hi : i < k := (hP a).digit_lt 0 hk
  obtain ⟨T₀, hT₀⟩ := D.stable_i i hi
  let Y := D.key i T₀
  obtain ⟨T₁, hT₁⟩ := D.cutoff Y
  obtain ⟨T₂, z, hz, hzY⟩ := D.unbounded Y
  let U := max T₀ (max T₁ T₂)
  have hT₀U : T₀ ≤ U := le_max_left _ _
  have hT₁U : T₁ ≤ U := (le_max_left T₁ T₂).trans (le_max_right _ _)
  have hT₂U : T₂ ≤ U := (le_max_right T₁ T₂).trans (le_max_right _ _)
  have hiU : D.key i U = Y := hT₀ U hT₀U
  have hzU : Y < D.key z U := hzY.trans_le (D.mono_s z hT₂U)
  obtain ⟨j, hjk, hji⟩ := (hP U).onto i hi
  have hjpos : 0 < j := by
    by_contra h
    have hj0 : j = 0 := le_antisymm (not_lt.mp h) zero_le
    have hfirst := (hP U).key_le_first hz
    have hzero : seqAt w (P U) 0 = i := by simpa only [hj0] using hji
    rw [hzero, hiU] at hfirst
    exact not_lt_of_ge hfirst hzU
  have hjkey : D.key (seqAt w (P U) j) U = Y := by rw [hji, hiU]
  have hfreeze (s : M) (hs : U ≤ s) :
      ∀ v, v < k →
        (D.key v U ≤ Y → D.key v s = D.key v U) ∧
        (Y < D.key v U → Y < D.key v s) := by
    intro v hv
    constructor
    · intro hvY
      have hv₁ : D.key v T₁ ≤ Y := (D.mono_s v hT₁U).trans hvY
      exact ((hT₁ s (hT₁U.trans hs) v hv).1 hv₁).trans
        ((hT₁ U hT₁U v hv).1 hv₁).symm
    · intro hvY
      exact hvY.trans_le (D.mono_s v hs)
  have hlow (l : M) (hjl : j ≤ l) (hlk : l < k) :
      D.key (seqAt w (P U) l) U ≤ Y := by
    rcases eq_or_lt_of_le hjl with h | h
    · simpa only [← h, hjkey] using (le_refl Y)
    · exact (hP U).descending j l h hlk |>.le.trans (le_of_eq hjkey)
  have hsuffix (s : M) (hs : U ≤ s) (l : M) (hjl : j ≤ l) (hlk : l < k) :
      seqAt w (P U) l = seqAt w (P s) l :=
    IsKeyPermutation.digit_eq_of_cutoff hI0 (hP U) (hP s)
      (hfreeze s hs) hlk (hlow l hjl hlk)
  have hdiffj : seqAt w (P a) j ≠ seqAt w (P U) j := by
    intro heq
    have hj0 : j = 0 := (hP a).injective hjk hk (heq.trans hji)
    exact (ne_of_gt hjpos) hj0
  obtain ⟨q, hqk, hdiffq, habove⟩ :=
    exists_greatest_seq_difference hI0 ⟨j, hjk, hdiffj⟩
  have hjq : j ≤ q := by
    by_contra h
    exact hdiffj (habove j (not_le.mp h) hjk)
  rcases lt_or_gt_of_ne hdiffq with hlt | hgt
  · left
    refine ⟨U, fun s hs ↦ ?_⟩
    apply seqCode_lt_of_greatest_difference hI0
      (hP a).code_lt (hP s).code_lt hqk
    · simpa only [← hsuffix s hs q hjq hqk] using hlt
    · intro l hql hlk
      exact (habove l hql hlk).trans
        (hsuffix s hs l (hjq.trans hql.le) hlk)
  · right
    refine ⟨U, fun s hs ↦ ?_⟩
    apply seqCode_lt_of_greatest_difference hI0
      (hP s).code_lt (hP a).code_lt hqk
    · simpa only [← hsuffix s hs q hjq hqk] using hgt
    · intro l hql hlk
      exact ((habove l hql hlk).trans
        (hsuffix s hs l (hjq.trans hql.le) hlk)).symm

end BoundedHindman.DTwoBounding
