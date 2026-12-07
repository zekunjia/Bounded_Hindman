import Bounded_Hindman.SeparationNullInstance
import Bounded_Hindman.SeparationRainbow
import Bounded_Hindman.SeparationRainbowExtension

namespace BoundedHindman.Separation

open Computability PaperLib.Computability MeasureTheory
open scoped Computability

theorem rainbowExtension_nullSolution (c : ℕ → Bool) :
    RainbowExtension (NullSolutionSection c) :=
  rainbowExtension_of_dnc_extraction exists_rainbow_computableIn c

theorem exists_countermodel_with_computable_instance :
    ∃ (c : ℕ → Bool) (S : Set (Set ℕ)), Computable c ∧
      ModelsRCA0 ℕ S ∧ ModelsRRTTwo S ∧
      seqToSet c ∈ S ∧ ∀ H ∈ S, ¬ exactTwoSolution c H := by
  obtain ⟨c, hc, hnull⟩ := exists_computable_null_exactTwo_instance
  obtain ⟨S, hRCA, hRRT, hcS, hno⟩ :=
    omegaModel_no_solution_of_null_instance_and_rainbow_extension c hc hnull
      (rainbowExtension_nullSolution c)
  exact ⟨c, S, hc, hRCA, hRRT, hcS, hno⟩

theorem exists_omegaModel_RRTTwo_not_HTExactTwo :
    ∃ S : Set (Set ℕ), ModelsRCA0 ℕ S ∧ ModelsRRTTwo S ∧ ¬ ModelsHTExactTwo S := by
  obtain ⟨c, S, _, hRCA, hRRT, hcS, hno⟩ := exists_countermodel_with_computable_instance
  refine ⟨S, hRCA, hRRT, ?_⟩
  intro hHT
  obtain ⟨H, hHS, hH⟩ := hHT c hcS
  exact hno H hHS hH

theorem not_omegaEntails_HTExactTwo_of_RRTTwo :
    ¬ (∀ S : Set (Set ℕ), ModelsRCA0 ℕ S → ModelsRRTTwo S → ModelsHTExactTwo S) := by
  intro h
  obtain ⟨S, hRCA, hRRT, hnot⟩ := exists_omegaModel_RRTTwo_not_HTExactTwo
  exact hnot (h S hRCA hRRT)

theorem exists_dnc_degree_missing_computable_instance :
    ∃ (c : ℕ → Bool) (A : Set ℕ) (g : ℕ → ℕ), Computable c ∧
      IsDNCRelativeTo (∅ : Set ℕ).jump g ∧ ComputableIn {A.oracle} g ∧
      ∀ H : Set ℕ, H.oracle ≤ᵀ A.oracle → ¬ exactTwoSolution c H := by
  obtain ⟨c, hc, hnull⟩ := exists_computable_null_exactTwo_instance
  obtain ⟨Y, g, hg, hcomp, hno⟩ := dnc_counterexample_of_null_instance c hnull
  refine ⟨c, seqToSet Y, g, hc, hg, hcomp, ?_⟩
  intro H hred hH
  exact hno ⟨H, hH, hred⟩

end BoundedHindman.Separation
