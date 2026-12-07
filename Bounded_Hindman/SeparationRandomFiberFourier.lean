module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.UrysohnsLemma
public import Bounded_Hindman.SeparationSturmianDefs

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace BoundedHindman.Separation

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

lemma circle_integrable (f : C(UnitCircle, ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def sampleAverage (a : ℕ → UnitCircle) (N : ℕ)
    (f : UnitCircle → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (a k)

lemma sampleAverage_add (a : ℕ → UnitCircle) (N : ℕ)
    (f g : UnitCircle → ℂ) :
    sampleAverage a N (fun x ↦ f x + g x) =
      sampleAverage a N f + sampleAverage a N g := by
  simp only [sampleAverage, Finset.sum_add_distrib, mul_add]

lemma sampleAverage_smul (a : ℕ → UnitCircle) (N : ℕ)
    (z : ℂ) (f : UnitCircle → ℂ) :
    sampleAverage a N (fun x ↦ z • f x) = z • sampleAverage a N f := by
  simp only [sampleAverage, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma sampleAverage_sub (a : ℕ → UnitCircle) (N : ℕ)
    (f g : UnitCircle → ℂ) :
    sampleAverage a N (fun x ↦ f x - g x) =
      sampleAverage a N f - sampleAverage a N g := by
  simp only [sampleAverage, Finset.sum_sub_distrib, mul_sub]

lemma sampleAverage_const (a : ℕ → UnitCircle) {N : ℕ} (hN : 0 < N) (z : ℂ) :
    sampleAverage a N (fun _ ↦ z) = z := by
  simp only [sampleAverage, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hN.ne') z

lemma norm_sampleAverage_le (a : ℕ → UnitCircle) {N : ℕ} (hN : 0 < N)
    (f : UnitCircle → ℂ) {C : ℝ} (hf : ∀ k < N, ‖f (a k)‖ ≤ C) :
    ‖sampleAverage a N f‖ ≤ C := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    ‖sampleAverage a N f‖ = (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, f (a k)‖ := by
      simp [sampleAverage]
    _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖f (a k)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, C :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k hk ↦ hf k (Finset.mem_range.mp hk)) (by positivity)
    _ = C := by simp [inv_mul_cancel_left₀ hNr.ne']

lemma norm_sampleAverage_sub_le (a : ℕ → UnitCircle) {N : ℕ} (hN : 0 < N)
    (f g : C(UnitCircle, ℂ)) :
    ‖sampleAverage a N f - sampleAverage a N g‖ ≤ ‖f - g‖ := by
  rw [← sampleAverage_sub]
  exact norm_sampleAverage_le a hN _ fun k _ ↦ (f - g).norm_coe_le_norm (a k)

lemma norm_circle_integral_sub_le (f g : C(UnitCircle, ℂ)) :
    ‖(∫ x, f x ∂AddCircle.haarAddCircle) -
      (∫ x, g x ∂AddCircle.haarAddCircle)‖ ≤ ‖f - g‖ := by
  rw [← integral_sub (circle_integrable f) (circle_integrable g)]
  simpa using (norm_integral_le_of_norm_le_const
    (μ := AddCircle.haarAddCircle) (f := fun x ↦ f x - g x)
    (Filter.Eventually.of_forall fun x ↦ (f - g).norm_coe_le_norm x))

lemma integral_circle_fourier (h : ℤ) :
    (∫ x : UnitCircle, fourier h x ∂AddCircle.haarAddCircle) =
      if h = 0 then 1 else 0 := by
  have hh := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) h) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using hh

theorem continuous_average_tendsto_of_fourier
    (a : ℕ → UnitCircle) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hfourier : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun j ↦ sampleAverage a (N j) (fourier h)) atTop (𝓝 0))
    (f : C(UnitCircle, ℂ)) :
    Tendsto (fun j ↦ sampleAverage a (N j) f) atTop
      (𝓝 (∫ x, f x ∂AddCircle.haarAddCircle)) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      Tendsto (fun j ↦ sampleAverage a (N j) g) atTop
        (𝓝 (∫ x, g x ∂AddCircle.haarAddCircle)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨h, rfl⟩ := hg
      rw [integral_circle_fourier]
      by_cases hh : h = 0
      · subst h
        have hz : (fourier (T := (1 : ℝ)) 0 : UnitCircle → ℂ) = fun _ ↦ 1 :=
          funext fun _ ↦ fourier_zero
        simp only [hz, sampleAverage_const a (hN _), ite_true]
        exact tendsto_const_nhds
      · simpa only [hh, ite_false] using hfourier h hh
    | zero => simp [sampleAverage]
    | add g h _ _ hg hh =>
      change Tendsto (fun j ↦ sampleAverage a (N j) (fun x ↦ g x + h x)) atTop
        (𝓝 (∫ x, (g x + h x) ∂AddCircle.haarAddCircle))
      simpa only [sampleAverage_add,
        integral_add (circle_integrable g) (circle_integrable h)] using hg.add hh
    | smul z g _ hg =>
      change Tendsto (fun j ↦ sampleAverage a (N j) (fun x ↦ z • g x)) atTop
        (𝓝 (∫ x, (z • g x) ∂AddCircle.haarAddCircle))
      simpa only [sampleAverage_smul, integral_smul] using
        hg.const_smul z
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hfcl : f ∈ closure
      (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(UnitCircle, ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hfcl (ε / 3) (by positivity)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hspan g hg) (ε / 3) (by positivity)
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1 := norm_sampleAverage_sub_le a (hN j) f g
  have h2 := hJ j hj
  have h3 := norm_circle_integral_sub_le g f
  rw [dist_eq_norm] at hfg h2 ⊢
  rw [norm_sub_rev g f] at h3
  have ht := norm_add_le
    (sampleAverage a (N j) f - sampleAverage a (N j) g)
    (sampleAverage a (N j) g - ∫ x, g x ∂AddCircle.haarAddCircle)
  have ht' := norm_add_le
    ((sampleAverage a (N j) f - sampleAverage a (N j) g) +
      (sampleAverage a (N j) g - ∫ x, g x ∂AddCircle.haarAddCircle))
    ((∫ x, g x ∂AddCircle.haarAddCircle) - ∫ x, f x ∂AddCircle.haarAddCircle)
  ring_nf at ht ht'
  linarith

theorem not_confined_of_fourier
    (a : ℕ → UnitCircle) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hfourier : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun j ↦ sampleAverage a (N j) (fourier h)) atTop (𝓝 0))
    (C : Set UnitCircle) (hC : IsClosed C) (hne : C ≠ Set.univ) :
    ¬ ∀ k, a k ∈ C := by
  intro ha
  have hx' : ∃x, x ∉ C := by
    by_contra h
    apply hne
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hx'
  obtain ⟨f, hfC, hfx, hf01⟩ := exists_continuous_zero_one_of_isClosed hC
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr hx)
  have hfx1 : f x = 1 := hfx (Set.mem_singleton x)
  have hpos : 0 < ∫ y, f y ∂AddCircle.haarAddCircle :=
    integral_pos_of_integrable_nonneg_ne_zero f.continuous
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (fun y ↦ (hf01 y).1) (by rw [hfx1]; norm_num)
  let fc : C(UnitCircle, ℂ) := ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hz : ∀ j, sampleAverage a (N j) fc = 0 := by
    intro j
    have heq : ∀k, fc (a k) = 0 := fun k ↦ by
      change (f (a k) : ℂ) = 0
      simp [hfC (ha k)]
    simp [sampleAverage, heq]
  have ht := continuous_average_tendsto_of_fourier a N hN hfourier fc
  have hint : (∫ y, fc y ∂AddCircle.haarAddCircle) = 0 :=
    tendsto_nhds_unique ht (by simpa only [hz] using
      (tendsto_const_nhds : Tendsto (fun _j : ℕ ↦ (0 : ℂ)) atTop (𝓝 0)))
  have hre := congrArg Complex.re hint
  have hintreal : ∫ y, f y ∂AddCircle.haarAddCircle = 0 := by
    change (∫ y, (f y : ℂ) ∂AddCircle.haarAddCircle).re = 0 at hre
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using hre
  linarith

end BoundedHindman.Separation
