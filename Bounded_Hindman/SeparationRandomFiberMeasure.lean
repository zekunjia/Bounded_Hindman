import Bounded_Hindman.SeparationRandomFiberFourier

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal

namespace BoundedHindman.Separation

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

theorem integral_norm_fourier_sum_sq (a : ℕ → ℤ) (ha : Function.Injective a) (N : ℕ) :
    (∫ β : UnitCircle, ‖∑ k ∈ Finset.range N, fourier (a k) β‖ ^ 2
      ∂AddCircle.haarAddCircle) = N := by
  let F : C(UnitCircle, ℂ) := ∑ k ∈ Finset.range N, fourier (a k)
  have ho := (orthonormal_fourier (T := (1 : ℝ))).comp a ha
  have hi := ho.inner_sum (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (Finset.range N)
  have ht : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F =
      ∑ k ∈ Finset.range N, fourierLp 2 (a k) := by
    simp only [F, map_sum, fourierLp]
  simp only [one_smul, map_one, mul_one, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Function.comp_apply] at hi
  rw [← ht, ContinuousMap.inner_toLp] at hi
  have hi' : (∫ β : UnitCircle, ((‖F β‖ ^ 2 : ℝ) : ℂ)
      ∂AddCircle.haarAddCircle) = N := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using hi
  rw [integral_complex_ofReal] at hi'
  have hr : (∫ β : UnitCircle, ‖F β‖ ^ 2 ∂AddCircle.haarAddCircle) = N := by
    exact_mod_cast hi'
  simpa only [F, ContinuousMap.sum_apply] using hr

noncomputable def frequencyAverage (a : ℕ → ℕ) (h : ℤ) (N : ℕ)
    (β : UnitCircle) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, fourier (h * (a k : ℤ)) β

lemma continuous_frequencyAverage (a : ℕ → ℕ) (h : ℤ) (N : ℕ) :
    Continuous (frequencyAverage a h N) := by
  unfold frequencyAverage
  fun_prop

theorem integral_norm_frequencyAverage_sq (a : ℕ → ℕ) (ha : Function.Injective a)
    (h : ℤ) (hh : h ≠ 0) (N : ℕ) (hN : 0 < N) :
    (∫ β : UnitCircle, ‖frequencyAverage a h N β‖ ^ 2
      ∂AddCircle.haarAddCircle) = (N : ℝ)⁻¹ := by
  have hf : Function.Injective (fun k ↦ h * (a k : ℤ)) := by
    intro k l heq
    apply ha
    exact_mod_cast (mul_left_cancel₀ hh heq)
  have hform : ∀ β : UnitCircle,
      ‖frequencyAverage a h N β‖ ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ‖∑ k ∈ Finset.range N, fourier (h * (a k : ℤ)) β‖ ^ 2 := by
    intro β
    simp [frequencyAverage, mul_pow]
  simp_rw [hform]
  rw [integral_const_mul, integral_norm_fourier_sum_sq _ hf]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem measure_large_frequencyAverage (a : ℕ → ℕ) (ha : Function.Injective a)
    (h : ℤ) (hh : h ≠ 0) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    AddCircle.haarAddCircle {β : UnitCircle | ε < ‖frequencyAverage a h N β‖} ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ / ε ^ 2) := by
  have hcont : Continuous (fun β ↦ ‖frequencyAverage a h N β‖ ^ 2) :=
    (continuous_frequencyAverage a h N).norm.pow 2
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := AddCircle.haarAddCircle)
    (Filter.Eventually.of_forall fun β ↦ sq_nonneg ‖frequencyAverage a h N β‖)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (ε ^ 2)
  rw [integral_norm_frequencyAverage_sq a ha h hh N hN] at hm
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  have hsub : {β : UnitCircle | ε < ‖frequencyAverage a h N β‖} ⊆
      {β | ε ^ 2 ≤ ‖frequencyAverage a h N β‖ ^ 2} := by
    intro β hβ
    change ε < ‖frequencyAverage a h N β‖ at hβ
    change ε ^ 2 ≤ ‖frequencyAverage a h N β‖ ^ 2
    nlinarith [norm_nonneg (frequencyAverage a h N β)]
  have hmono := measureReal_mono (μ := AddCircle.haarAddCircle) hsub
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  change AddCircle.haarAddCircle.real {β | ε < ‖frequencyAverage a h N β‖} * ε ^ 2 ≤ _
  nlinarith

def sampleSize (j : ℕ) : ℕ := 2 ^ (4 * j)

lemma sampleSize_pos (j : ℕ) : 0 < sampleSize j := by
  exact Nat.pow_pos (by norm_num)

theorem measure_sample_deviation (a : ℕ → ℕ) (ha : Function.Injective a)
    (h : ℤ) (hh : h ≠ 0) (j : ℕ) :
    AddCircle.haarAddCircle
      {β : UnitCircle | (2 : ℝ)⁻¹ ^ j < ‖frequencyAverage a h (sampleSize j) β‖} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (2 * j) := by
  have heq : (sampleSize j : ℝ)⁻¹ / ((2 : ℝ)⁻¹ ^ j) ^ 2 = (2 : ℝ)⁻¹ ^ (2 * j) := by
    simp only [sampleSize, Nat.cast_pow, Nat.cast_ofNat, inv_pow, ← pow_mul]
    rw [show 4 * j = 2 * j + j * 2 by omega, pow_add]
    field_simp
  have hm := measure_large_frequencyAverage a ha h hh (sampleSize j) (sampleSize_pos j)
    ((2 : ℝ)⁻¹ ^ j) (by positivity)
  rw [heq, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat] at hm
  exact hm

end BoundedHindman.Separation
