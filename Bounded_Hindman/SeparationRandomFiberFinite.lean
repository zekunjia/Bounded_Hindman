import Bounded_Hindman.SeparationRandomFiberEvents

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace BoundedHindman.Separation

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private theorem getD_eq_getElem (A : List ℕ) {k : ℕ} (hk : k < A.length) :
    A.getD k 0 = A[k] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem fourier_eq_complex_exponential (h : ℤ) (a : ℕ) (β : ℝ) :
    fourier (h * (a : ℤ)) (β : UnitCircle) =
      Complex.exp (((2 * Real.pi * h * (a : ℝ) * β : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem trigEnergy_eq_norm_fourier_sum_sq (A : List ℕ) (h : ℤ) (β : ℝ) :
    trigEnergy A h β =
      ‖∑ k ∈ Finset.range A.length, fourier (h * (A.getD k 0 : ℤ)) (β : UnitCircle)‖ ^ 2 := by
  have hre : (∑ k ∈ Finset.range A.length,
      fourier (h * (A.getD k 0 : ℤ)) (β : UnitCircle)).re = trigSum A h Real.cos β := by
    change Complex.reAddGroupHom _ = _
    rw [map_sum]
    unfold trigSum
    apply Finset.sum_congr rfl
    intro k _
    rw [fourier_eq_complex_exponential]
    change (Complex.exp _).re = _
    rw [Complex.exp_ofReal_mul_I_re]
  have him : (∑ k ∈ Finset.range A.length,
      fourier (h * (A.getD k 0 : ℤ)) (β : UnitCircle)).im = trigSum A h Real.sin β := by
    change Complex.imAddGroupHom _ = _
    rw [map_sum]
    unfold trigSum
    apply Finset.sum_congr rfl
    intro k _
    rw [fourier_eq_complex_exponential]
    change (Complex.exp _).im = _
    rw [Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  unfold trigEnergy
  ring

theorem energy_threshold_iff_deviation_of_prefix (A : List ℕ) (a : ℕ → ℕ)
    (h : ℤ) (N : ℕ) (hN : 0 < N) (hlen : A.length = N)
    (hprefix : ∀ k < N, A.getD k 0 = a k) (ε : ℝ) (hε : 0 ≤ ε) (β : ℝ) :
    (N : ℝ) ^ 2 * ε ^ 2 < trigEnergy A h β ↔
      ε < ‖frequencyAverage a h N (β : UnitCircle)‖ := by
  have hE : trigEnergy A h β =
      ‖∑ k ∈ Finset.range N, fourier (h * (a k : ℤ)) (β : UnitCircle)‖ ^ 2 := by
    rw [trigEnergy_eq_norm_fourier_sum_sq, hlen]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    rw [hprefix k (Finset.mem_range.mp hk)]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hnorm : ‖frequencyAverage a h N (β : UnitCircle)‖ =
      ‖∑ k ∈ Finset.range N, fourier (h * (a k : ℤ)) (β : UnitCircle)‖ / N := by
    simp only [frequencyAverage, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    ring
  rw [hE, hnorm, lt_div_iff₀ hNr, ← mul_pow]
  simpa only [mul_comm ε (N : ℝ)] using
    (sq_lt_sq₀ (mul_nonneg hNr.le hε)
      (norm_nonneg (∑ k ∈ Finset.range N,
        fourier (h * (a k : ℤ)) (β : UnitCircle))))

theorem energy_threshold_iff_deviation (a : ℕ → ℕ) (h : ℤ)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) (β : ℝ) :
    (N : ℝ) ^ 2 * ε ^ 2 < trigEnergy (List.ofFn (fun k : Fin N ↦ a k)) h β ↔
      ε < ‖frequencyAverage a h N (β : UnitCircle)‖ := by
  apply energy_threshold_iff_deviation_of_prefix _ a h N hN List.length_ofFn
    (fun k hk ↦ ?_) ε hε β
  rw [getD_eq_getElem _ (by simpa using hk)]
  simp only [List.getElem_ofFn]

private def extendFiniteOutputs (A : List ℕ) (n : ℕ) : ℕ :=
  if n < A.length then A.getD n 0
  else (∑ k ∈ Finset.range A.length, A.getD k 0) + n + 1

private theorem extendFiniteOutputs_prefix (A : List ℕ) {n : ℕ} (hn : n < A.length) :
    extendFiniteOutputs A n = A.getD n 0 := by simp only [extendFiniteOutputs, ite_eq_left hn]

private theorem extendFiniteOutputs_injective {A : List ℕ} (hA : A.Nodup) :
    Function.Injective (extendFiniteOutputs A) := by
  intro n m heq
  have hget (k : ℕ) (hk : k < A.length) :
      A.getD k 0 ≤ ∑ i ∈ Finset.range A.length, A.getD i 0 :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (A.getD i 0)) (Finset.mem_range.mpr hk)
  by_cases hn : n < A.length <;> by_cases hm : m < A.length
  · simp only [extendFiniteOutputs, ite_eq_left hn, ite_eq_left hm,
      getD_eq_getElem _ hn, getD_eq_getElem _ hm] at heq
    exact hA.getElem_inj_iff.mp heq
  · simp only [extendFiniteOutputs, ite_eq_left hn, ite_eq_right hm] at heq
    have hh := hget n hn
    omega
  · simp only [extendFiniteOutputs, ite_eq_right hn, ite_eq_left hm] at heq
    have hh := hget m hm
    omega
  · simp only [extendFiniteOutputs, ite_eq_right hn, ite_eq_right hm] at heq
    omega

theorem measure_trigEnergy_deviation (A : List ℕ) (hA : A.Pairwise (· < ·))
    (h : ℤ) (hh : h ≠ 0) (j : ℕ) (hlen : A.length = sampleSize j) :
    volume {β : ℝ | β ∈ Ioo (0 : ℝ) 1 ∧
      (A.length : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 2 < trigEnergy A h β} ≤
        (2 : ℝ≥0∞)⁻¹ ^ (2 * j) := by
  let a := extendFiniteOutputs A
  have ha : Function.Injective a := extendFiniteOutputs_injective hA.nodup
  let E : Set UnitCircle := {β | (2 : ℝ)⁻¹ ^ j < ‖frequencyAverage a h (sampleSize j) β‖}
  have hE : MeasurableSet E :=
    (isOpen_lt continuous_const (continuous_frequencyAverage a h (sampleSize j)).norm).measurableSet
  have hsub : {β : ℝ | β ∈ Ioo (0 : ℝ) 1 ∧
      (A.length : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 2 < trigEnergy A h β} ⊆
      (((↑) : ℝ → UnitCircle) ⁻¹' E) ∩ Ioc (0 : ℝ) (0 + 1) := by
    intro β hβ
    refine ⟨?_, hβ.1.1, by simpa using hβ.1.2.le⟩
    change (2 : ℝ)⁻¹ ^ j < ‖frequencyAverage a h (sampleSize j) (β : UnitCircle)‖
    apply (energy_threshold_iff_deviation_of_prefix A a h (sampleSize j)
      (sampleSize_pos j) hlen (fun k hk ↦ ?_) _ (by positivity) β).mp
    · simpa only [hlen] using hβ.2
    · exact (extendFiniteOutputs_prefix A (by simpa only [hlen] using hk)).symm
  have hpres := AddCircle.measurePreserving_mk (1 : ℝ) 0
  calc
    volume {β : ℝ | β ∈ Ioo (0 : ℝ) 1 ∧
        (A.length : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 2 < trigEnergy A h β}
        ≤ volume ((((↑) : ℝ → UnitCircle) ⁻¹' E) ∩ Ioc (0 : ℝ) (0 + 1)) := measure_mono hsub
    _ = (volume.restrict (Ioc (0 : ℝ) (0 + 1))) (((↑) : ℝ → UnitCircle) ⁻¹' E) :=
      (Measure.restrict_apply (hE.preimage hpres.measurable)).symm
    _ = volume E := hpres.measure_preimage hE.nullMeasurableSet
    _ = AddCircle.haarAddCircle E := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      simp
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * j) := measure_sample_deviation a ha h hh j

end BoundedHindman.Separation
