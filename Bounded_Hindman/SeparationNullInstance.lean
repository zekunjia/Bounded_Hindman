import Bounded_Hindman.SeparationModel
import Bounded_Hindman.SeparationRandomSlope
import Bounded_Hindman.SeparationSturmian
import Bounded_Hindman.SeparationComputability
import Bounded_Hindman.SeparationRandomFiber

namespace BoundedHindman.Separation

open Computability PaperLib.Computability MeasureTheory
open scoped Computability

theorem null_instance_of_random_fiber_obstruction
    (hFiber : ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 → IsRealMartinLofRandom α →
      ∀ᵐ X ∂fairCoinMeasure, ∀ a : ℕ → ℕ, StrictMono a →
        ComputableIn {(seqToSet X).oracle} a →
        ∀ ρ : UnitCircle, ∀ C : Set UnitCircle, IsClosed C → C ≠ Set.univ →
          ¬ ∀ k, ρ + (((a k : ℝ) * α : ℝ) : UnitCircle) ∈ C) :
    ∃ c : ℕ → Bool, Computable c ∧
      fairCoinMeasure {X | computesExactTwo c X} = 0 := by
  obtain ⟨α, r, hrand, hα, hr, hlim⟩ := exists_random_approximable_slope
  obtain ⟨c, hc, hconf⟩ := exists_computable_rotation_color hα hrand.irrational r hr hlim
  refine ⟨c, hc, ?_⟩
  have hae : ∀ᵐ X ∂fairCoinMeasure, ¬ computesExactTwo c X := by
    filter_upwards [hFiber α hα hrand] with X hX
    rintro ⟨H, hH, hred⟩
    obtain ⟨a, ha, hcomp, _, hsub⟩ := exists_strictMono_computableIn_subset hH.1 hred
    obtain ⟨q, ρ, hρ⟩ := hconf H hH
    exact hX a ha hcomp ρ (closedColorArc α q) (isClosed_closedColorArc α q)
      (closedColorArc_ne_univ hα q) (fun k ↦ hρ (a k) (hsub ⟨k, rfl⟩))
  simpa only [ae_iff, not_not] using hae

theorem exists_computable_null_exactTwo_instance :
    ∃ c : ℕ → Bool, Computable c ∧
      fairCoinMeasure {X | computesExactTwo c X} = 0 :=
  null_instance_of_random_fiber_obstruction fun _ h01 hrand ↦
    random_fiber_ae_not_confined h01 hrand

end BoundedHindman.Separation
