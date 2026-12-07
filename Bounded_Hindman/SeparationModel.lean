import Bounded_Hindman.SeparationChain
import Bounded_Hindman.SeparationNull
import Bounded_Hindman.SeparationSturmianDefs

namespace BoundedHindman.Separation

open Computability PaperLib.Computability MeasureTheory
open scoped Computability

def computesExactTwo (c : ℕ → Bool) (X : Cantor) : Prop :=
  ∃ H : Set ℕ, exactTwoSolution c H ∧ H.oracle ≤ᵀ seqOracle X

def ModelsHTExactTwo (S : Set (Set ℕ)) : Prop :=
  ∀ c : ℕ → Bool, seqToSet c ∈ S → ∃ H ∈ S, exactTwoSolution c H

theorem computesExactTwo_turingUpward (c : ℕ → Bool) :
    TuringUpward {X | computesExactTwo c X} := by
  intro A B hAB hA
  obtain ⟨H, hH, hHA⟩ := hA
  exact ⟨H, hH, hHA.trans hAB⟩

def NullSolutionSection (c : ℕ → Bool) (A : Set ℕ) : Prop :=
  NullAbove {X | computesExactTwo c X} (setToSeq A)

theorem NullSolutionSection.no_computable_solution {c : ℕ → Bool} {A H : Set ℕ}
    (hA : NullSolutionSection c A) (hHA : H.oracle ≤ᵀ A.oracle) :
    ¬ exactTwoSolution c H := by
  intro hH
  apply NullAbove.not_mem (computesExactTwo_turingUpward c) hA
  refine ⟨H, hH, ?_⟩
  simpa only [seqOracle_def, seqToSet_setToSeq] using hHA

theorem omegaModel_no_solution_of_null_instance_and_rainbow_extension
    (c : ℕ → Bool) (hc : Computable c)
    (hnull : fairCoinMeasure {X | computesExactTwo c X} = 0)
    (hE : RainbowExtension (NullSolutionSection c)) :
    ∃ S : Set (Set ℕ), ModelsRCA0 ℕ S ∧ ModelsRRTTwo S ∧
      seqToSet c ∈ S ∧ ∀ H ∈ S, ¬ exactTwoSolution c H := by
  have h0 : NullSolutionSection c ∅ := by
    simpa only [NullSolutionSection, setToSeq_empty] using
      nullAbove_false (computesExactTwo_turingUpward c) hnull
  obtain ⟨A, hA, hchain, hRRT⟩ := exists_rainbow_chain h0 hE
  have hI := isTuringIdeal_chainOmegaModel hchain
  have hcS : seqToSet c ∈ chainOmegaModel A :=
    hI.mem_of_computablePred (computablePred_mem_seqToSet_iff.mpr hc)
  refine ⟨chainOmegaModel A, modelsRCA0_nat_iff_isTuringIdeal.mpr hI, hRRT, hcS, ?_⟩
  intro H hHS hH
  obtain ⟨n, hn⟩ := hHS
  exact (hA n).no_computable_solution hn hH

theorem omegaModel_of_null_instance_and_rainbow_extension
    (c : ℕ → Bool) (hc : Computable c)
    (hnull : fairCoinMeasure {X | computesExactTwo c X} = 0)
    (hE : RainbowExtension (NullSolutionSection c)) :
    ∃ S : Set (Set ℕ), ModelsRCA0 ℕ S ∧ ModelsRRTTwo S ∧ ¬ ModelsHTExactTwo S := by
  obtain ⟨S, hRCA, hRRT, hcS, hno⟩ :=
    omegaModel_no_solution_of_null_instance_and_rainbow_extension c hc hnull hE
  refine ⟨S, hRCA, hRRT, ?_⟩
  intro hHT
  obtain ⟨H, hHS, hH⟩ := hHT c hcS
  exact hno H hHS hH

theorem dnc_counterexample_of_null_instance (c : ℕ → Bool)
    (hnull : fairCoinMeasure {X | computesExactTwo c X} = 0) :
    ∃ (Y : Cantor) (g : ℕ → ℕ),
      IsDNCRelativeTo (∅ : Set ℕ).jump g ∧ ComputableIn {seqOracle Y} g ∧
      ¬ computesExactTwo c Y := by
  obtain ⟨Y, hY, hg⟩ := exists_dnc_sampler_avoiding (∅ : Set ℕ).jump _ hnull
  exact ⟨Y, prefixSampler Y, hg, computableIn_prefixSampler Y, hY⟩

end BoundedHindman.Separation
