import Bounded_Hindman.SeparationRandomFiberSections

namespace BoundedHindman.Separation

open Set Filter Topology MeasureTheory Computability
open scoped ENNReal

set_option maxHeartbeats 1000000

private lemma product_tail_bound (U : ℕ → Set (ℝ × (ℕ → Bool)))
    (hU : ∀ j, (volume.prod fairCoinMeasure) (U j) ≤ (2 : ℝ≥0∞)⁻¹ ^ (2*j))
    (m : ℕ) :
    (volume.prod fairCoinMeasure) (⋃ j ≥ m+1, U j) ≤ (2 : ℝ≥0∞)⁻¹ ^ (2*m) := by
  have hsub : (⋃ j ≥ m+1, U j) ⊆ ⋃ k, U (m+1+k) := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨j-(m+1), by simpa [Nat.add_sub_of_le hj] using hz⟩
  calc
    (volume.prod fairCoinMeasure) (⋃ j ≥ m+1, U j) ≤
        (volume.prod fairCoinMeasure) (⋃ k, U (m+1+k)) := measure_mono hsub
    _ ≤ ∑' k, (volume.prod fairCoinMeasure) (U (m+1+k)) := measure_iUnion_le _
    _ ≤ ∑' k, (2 : ℝ≥0∞)⁻¹ ^ (2*(m+1+k)) := tsum_le_tsum fun k ↦ hU _
    _ ≤ ∑' k, (2 : ℝ≥0∞)⁻¹ ^ (2*m+1+k) := by
      apply tsum_le_tsum
      intro k
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = (2 : ℝ≥0∞)⁻¹ ^ (2*m) := by
      simp_rw [show ∀k, 2*m+1+k = 2*m+(k+1) by omega, pow_add]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
      simp only [pow_one, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), mul_one]

theorem random_section_limsup_null (U : ℕ → Set (ℝ × (ℕ → Bool)))
    (hU : IsUniformProductOpen U)
    (hmass : ∀ j, (volume.prod fairCoinMeasure) (U j) ≤ (2 : ℝ≥0∞)⁻¹ ^ (2*j))
    {α : ℝ} (hα : IsRealMartinLofRandom α) :
    fairCoinMeasure {X | ∀ J, ∃ j ≥ J, (α,X) ∈ U j} = 0 := by
  let T : ℕ → Set (ℝ × (ℕ → Bool)) := fun m ↦ ⋃ j ≥ m+1, U j
  have hT : IsUniformProductOpen T :=
    hU.tail (fun m ↦ m+1) Primrec.succ.to_comp
  let V : ℕ → Set ℝ := fun m ↦
    {β | (2 : ℝ≥0∞)⁻¹^m < fairCoinMeasure {X | (β,X) ∈ T m}}
  have hV : IsUniformCEOpenRealSeq V := hT.sectionMeasure
  have hVm (m : ℕ) : volume (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    have hmeas := measurable_measure_prodMk_left (ν := fairCoinMeasure) (hT.measurableSet m)
    have hmark := meas_ge_le_lintegral_div (μ := volume) hmeas.aemeasurable
      (ε := (2 : ℝ≥0∞)⁻¹^m) (by simp) (by finiteness)
    rw [← Measure.prod_apply (hT.measurableSet m)] at hmark
    have hle := (measure_mono (μ := volume)
      (show V m ⊆ {β | (2 : ℝ≥0∞)⁻¹^m ≤ fairCoinMeasure {X | (β,X)∈T m}} from
        fun _ h ↦ (show (2 : ℝ≥0∞)⁻¹^m < _ from h).le)).trans hmark
    refine hle.trans ?_
    calc
      (volume.prod fairCoinMeasure) (T m) / ((2 : ℝ≥0∞)⁻¹^m) ≤
          (2 : ℝ≥0∞)⁻¹^(2*m) / ((2 : ℝ≥0∞)⁻¹^m) := by
        gcongr
        exact product_tail_bound U hmass m
      _ = (2 : ℝ≥0∞)⁻¹^m := by
        rw [show 2*m=m+m by omega, pow_add]
        exact ENNReal.mul_div_cancel_right (by simp) (by finiteness)
  have hsol : IsRealSolovayTest V := by
    refine ⟨hV, ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ?_⟩
    exact (tsum_le_tsum hVm).trans_eq ENNReal.tsum_geometric_two
  have hev : ∀ᶠ m in atTop, α ∉ V m :=
    not_frequently.mp (hα.not_capturesRealSolovay hsol)
  have hbound : ∀ᶠ m in atTop,
      fairCoinMeasure {X | ∀J,∃j≥J,(α,X)∈U j} ≤ (2 : ℝ≥0∞)⁻¹^m := by
    filter_upwards [hev] with m hm
    have hsec : fairCoinMeasure {X | (α,X)∈T m} ≤ (2 : ℝ≥0∞)⁻¹^m :=
      not_lt.mp hm
    refine (measure_mono (fun X hX ↦ ?_)).trans hsec
    obtain ⟨j, hj, hmem⟩ := hX (m+1)
    exact mem_iUnion₂.mpr ⟨j,hj,hmem⟩
  apply le_antisymm _ zero_le
  exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)) hbound

end BoundedHindman.Separation
