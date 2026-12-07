import Bounded_Hindman.SeparationRandomFiberMeasure

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace BoundedHindman.Separation

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

theorem fourier_add_argument (h : ℤ) (x y : UnitCircle) :
    fourier h (x + y) = fourier h x * fourier h y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_nat_mul_real (h : ℤ) (n : ℕ) (α : ℝ) :
    fourier h (((n : ℝ) * α : ℝ) : UnitCircle) =
      fourier (h * (n : ℤ)) (α : UnitCircle) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem sampleAverage_translated_rotation (a : ℕ → ℕ) (α : ℝ)
    (ρ : UnitCircle) (h : ℤ) (N : ℕ) :
    sampleAverage (fun k ↦ ρ + (((a k : ℝ) * α : ℝ) : UnitCircle)) N (fourier h) =
      fourier h ρ * frequencyAverage a h N (α : UnitCircle) := by
  unfold sampleAverage frequencyAverage
  simp only [fourier_add_argument, fourier_nat_mul_real, ← Finset.mul_sum]
  ring

theorem not_confined_rotation_of_frequency (a : ℕ → ℕ) (α : ℝ)
    (hF : ∀ h : ℤ, h ≠ 0 → Tendsto
      (fun j ↦ frequencyAverage a h (sampleSize j) (α : UnitCircle)) atTop (𝓝 0))
    (ρ : UnitCircle) (C : Set UnitCircle) (hC : IsClosed C) (hne : C ≠ Set.univ) :
    ¬ ∀ k, ρ + (((a k : ℝ) * α : ℝ) : UnitCircle) ∈ C := by
  apply not_confined_of_fourier
    (fun k ↦ ρ + (((a k : ℝ) * α : ℝ) : UnitCircle)) sampleSize sampleSize_pos
    (fun h hh ↦ ?_) C hC hne
  simpa only [sampleAverage_translated_rotation, mul_zero] using
    (tendsto_const_nhds.mul (hF h hh) : Tendsto
      (fun j ↦ fourier h ρ * frequencyAverage a h (sampleSize j) (α : UnitCircle))
      atTop (𝓝 (fourier h ρ * 0)))

end BoundedHindman.Separation
