import Bounded_Hindman.DTwoBoundingPermutation
import Bounded_Hindman.DTwoBoundingStage
import Bounded_Hindman.DTwoBoundingStability
import PaperLib.Logic.ReverseMathematics.WeakSubsystemEquiv

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace DTwoBounding

theorem not_all_fibers_bounded (hRCA : ModelsRCA0 M S) (hD : ModelsDTwo M S)
    (k : M) (c : M → M) (hc : IsCodedFun M S c) (hcolors : ∀ x, c x < k)
    (hfinite : ∀ i < k, ∃ b : M, ∀ x : M, c x = i → x ≤ b) : False := by
  let D := boundedKeyApproximation hRCA k c hc hcolors hfinite
  obtain ⟨P, hP, hperm⟩ := exists_coded_key_permutations hRCA D k
    (exists_key_permutation_of_approximation hRCA D)
  exact no_bounded_strict_comparison_sequence hRCA hD P hP (exp2 (k*k))
    (fun s ↦ (hperm s).code_lt)
    (strictComparisonStable_of_key_permutations hRCA.1.1 D P hperm)

end DTwoBounding

theorem modelsRT1Infty_of_modelsDTwo (hRCA : ModelsRCA0 M S)
    (hD : ModelsDTwo M S) : ModelsRT1Infty M S := by
  intro k _hk c hc hcolors
  by_contra hno
  apply DTwoBounding.not_all_fibers_bounded hRCA hD k c hc hcolors
  intro i hi
  have hni : ¬ ∀ b : M, ∃ x : M, b ≤ x ∧ c x = i :=
    fun h ↦ hno ⟨i,hi,h⟩
  obtain ⟨b,hb⟩ := not_forall.mp hni
  refine ⟨b,fun x hxi ↦ ?_⟩
  exact le_of_not_gt (fun hbx ↦ hb ⟨x,le_of_lt hbx,hxi⟩)

theorem modelsBSigmaTwo_of_modelsDTwo (hRCA : ModelsRCA0 M S)
    (hD : ModelsDTwo M S) : ModelsBSigma 2 M S :=
  (modelsRT1Infty_of_modelsDTwo hRCA hD).modelsBSigma_two hRCA.1

end BoundedHindman
