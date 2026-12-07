import Bounded_Hindman.SeparationRandomFiberPrograms
import Bounded_Hindman.SeparationRandomFiberFinite
import Bounded_Hindman.SeparationRandomFiberRotation

namespace BoundedHindman.Separation

open Set Filter Topology MeasureTheory Computability
open TauCeti.Oracle.Single
open scoped ENNReal

set_option maxHeartbeats 1000000

private theorem program_section_measure (e : Code) (h : ℤ) (hh : h ≠ 0)
    (j : ℕ) (X : ℕ → Bool) :
    volume {β : ℝ | (β,X) ∈ programBadEvent e h j} ≤ (2 : ℝ≥0∞)⁻¹^(2*j) := by
  classical
  by_cases hex : ∃ A : List ℕ,
      Encodable.encode A ∈ Code.eval ({z | X z = true} : Set ℕ).oracle e j ∧
      A.length = sampleSize j ∧ A.Pairwise (· < ·)
  · obtain ⟨A,hA,hlen,hsort⟩ := hex
    have hsub : {β : ℝ | (β,X) ∈ programBadEvent e h j} ⊆
        {β : ℝ | β ∈ Ioo 0 1 ∧ (A.length : ℝ)^2*((2 : ℝ)⁻¹^j)^2 < trigEnergy A h β} := by
      intro β hβ
      obtain ⟨h01,B,hB,_,_,he⟩ := hβ
      have hBA : B = A := Encodable.encode_injective (Part.mem_unique hB hA)
      subst B
      refine ⟨h01, ?_⟩
      simpa only [energyThreshold, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_inv, Rat.cast_ofNat, hlen] using he
    exact (measure_mono hsub).trans (measure_trigEnergy_deviation A hsort h hh j hlen)
  · have hempty : {β : ℝ | (β,X) ∈ programBadEvent e h j} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro β hβ
      obtain ⟨_,A,hA,hlen,hsort,_⟩ := hβ
      exact hex ⟨A,hA,hlen,hsort⟩
    rw [hempty, measure_empty]
    exact zero_le

theorem measure_programBadEvent (e : Code) (h : ℤ) (hh : h ≠ 0) (j : ℕ) :
    (volume.prod fairCoinMeasure) (programBadEvent e h j) ≤ (2 : ℝ≥0∞)⁻¹^(2*j) := by
  rw [Measure.prod_apply_symm ((isUniformProductOpen_programBadEvent e h).measurableSet j)]
  calc
    (∫⁻ X, volume ((fun β ↦ (β,X)) ⁻¹' programBadEvent e h j) ∂fairCoinMeasure) ≤
        ∫⁻ _X, (2 : ℝ≥0∞)⁻¹^(2*j) ∂fairCoinMeasure :=
      lintegral_mono fun X ↦ program_section_measure e h hh j X
    _ = _ := by simp

private theorem ae_program_deviations_finite {α : ℝ} (hα : IsRealMartinLofRandom α) :
    ∀ᵐ X ∂fairCoinMeasure, ∀ (e : Code) (h : ℤ), h ≠ 0 →
      ∀ᶠ j in atTop, (α,X) ∉ programBadEvent e h j := by
  apply (ae_all_iff).mpr
  intro e
  apply (ae_all_iff).mpr
  intro h
  by_cases hh : h = 0
  · exact ae_of_all _ fun _ hne ↦ False.elim (hne hh)
  · have hn := random_section_limsup_null (programBadEvent e h)
      (isUniformProductOpen_programBadEvent e h) (measure_programBadEvent e h hh) hα
    have hae : ∀ᵐ X ∂fairCoinMeasure, ¬ ∀J,∃j≥J,(α,X)∈programBadEvent e h j := by
      simpa only [ae_iff, not_not] using hn
    filter_upwards [hae] with X hX _
    rcases not_forall.mp hX with ⟨J,hJ⟩
    exact eventually_atTop.mpr ⟨J, fun j hj hmem ↦ hJ ⟨j,hj,hmem⟩⟩

theorem random_fiber_ae_fourier {α : ℝ} (hα01 : α ∈ Ioo 0 1)
    (hα : IsRealMartinLofRandom α) :
    ∀ᵐ X ∂fairCoinMeasure, ∀a : ℕ → ℕ, StrictMono a →
      ComputableIn {({z | X z = true} : Set ℕ).oracle} a →
      ∀h : ℤ, h ≠ 0 → Tendsto
        (fun j ↦ frequencyAverage a h (sampleSize j) (α : UnitCircle)) atTop (𝓝 0) := by
  filter_upwards [ae_program_deviations_finite hα] with X hX
  intro a ha hca
  let A : ℕ → List ℕ := fun j ↦ (List.range (sampleSize j)).map a
  have hA : ComputableIn {({z | X z = true} : Set ℕ).oracle} A :=
    comp_list_map (Primrec.list_range.computableIn.comp computable_sampleSize.computableIn)
      (hca.comp ComputableIn.snd)
  have hcode : ComputableIn {({z | X z = true} : Set ℕ).oracle}
      (fun j ↦ Encodable.encode (A j)) := Primrec.encode.computableIn.comp hA
  obtain ⟨e,he⟩ := Code.exists_code.mp (RecursiveIn.iff_nat.mp hcode)
  have hlen (j : ℕ) : (A j).length = sampleSize j := by simp [A]
  have hprefix (j k : ℕ) (hk : k < sampleSize j) : (A j).getD k 0 = a k := by
    simp [A, List.getD_eq_getElem?_getD, hk]
  have hsort (j : ℕ) : (A j).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    simp only [A, List.getElem_map, List.getElem_range]
    exact ha hik
  have heval (j : ℕ) : Encodable.encode (A j) ∈
      Code.eval ({z | X z = true} : Set ℕ).oracle e j := by
    rw [he]
    exact Part.mem_some _
  intro h hh
  have hbound : ∀ᶠ j in atTop,
      ‖frequencyAverage a h (sampleSize j) (α : UnitCircle)‖ ≤ (2 : ℝ)⁻¹^j := by
    filter_upwards [hX e h hh] with j hj
    apply le_of_not_gt
    intro hlarge
    apply hj
    refine ⟨hα01,A j,heval j,hlen j,hsort j,?_⟩
    have hen := (energy_threshold_iff_deviation_of_prefix (A j) a h (sampleSize j)
      (sampleSize_pos j) (hlen j) (hprefix j) ((2 : ℝ)⁻¹^j) (by positivity) α).mpr hlarge
    simpa only [energyThreshold, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_inv, Rat.cast_ofNat] using hen
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem random_fiber_ae_not_confined {α : ℝ} (hα01 : α ∈ Ioo 0 1)
    (hα : IsRealMartinLofRandom α) :
    ∀ᵐ X ∂fairCoinMeasure, ∀a : ℕ → ℕ, StrictMono a →
      ComputableIn {({z | X z = true} : Set ℕ).oracle} a →
      ∀ρ : UnitCircle, ∀C : Set UnitCircle, IsClosed C → C ≠ univ →
        ¬ ∀k, ρ + (((a k : ℝ) * α : ℝ) : UnitCircle) ∈ C := by
  filter_upwards [random_fiber_ae_fourier hα01 hα] with X hX
  intro a ha hca ρ C hC hne
  exact not_confined_rotation_of_frequency a α (hX a ha hca) ρ C hC hne

end BoundedHindman.Separation
