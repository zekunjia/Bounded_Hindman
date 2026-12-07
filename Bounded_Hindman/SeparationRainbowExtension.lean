import Bounded_Hindman.SeparationModel

namespace BoundedHindman.Separation

open Computability PaperLib.Computability
open scoped Computability

theorem rainbowExtension_of_dnc_extraction
    (hExtract : ∀ (Z : Set ℕ) (f : PairColoring),
      ComputableIn {Z.oracle} f → TwoBounded f →
      ∀ g : ℕ → ℕ, IsDNCRelativeTo Z.jump g →
      ∃ G : Set ℕ, G.Infinite ∧ Rainbow f G ∧
        G.oracle ≤ᵀ (Z.turingJoin (cantorGraph g)).oracle)
    (c : ℕ → Bool) : RainbowExtension (NullSolutionSection c) := by
  intro Z hZ f hf htwo
  obtain ⟨Y, hnull, hdnc⟩ := exists_dnc_null_extension
    (computesExactTwo_turingUpward c) hZ Z.jump
  obtain ⟨G, hGinf, hGrain, hGred⟩ := hExtract Z f hf htwo (prefixSampler Y) hdnc
  have hZred : Z.oracle ≤ᵀ seqOracle (joinSeq (setToSeq Z) Y) := by
    simpa only [seqOracle_def, seqToSet_setToSeq] using
      turingReducible_left_joinSeq (setToSeq Z) Y
  have hg : (cantorGraph (prefixSampler Y)).oracle ≤ᵀ seqOracle Y :=
    turingReducible_cantorGraph_iff.mpr (computableIn_prefixSampler Y)
  have hGj : G.oracle ≤ᵀ seqOracle (joinSeq (setToSeq Z) Y) :=
    hGred.trans (Set.oracle_turingJoin_turingReducible_iff.mpr
      ⟨hZred, hg.trans (turingReducible_right_joinSeq _ _)⟩)
  have hB : (Z.turingJoin G).oracle ≤ᵀ seqOracle (joinSeq (setToSeq Z) Y) :=
    Set.oracle_turingJoin_turingReducible_iff.mpr ⟨hZred, hGj⟩
  refine ⟨Z.turingJoin G, ?_, Set.oracle_turingReducible_turingJoin_left _ _,
    G, Set.oracle_turingReducible_turingJoin_right _ _, hGinf, hGrain⟩
  apply NullAbove.of_turingReducible (computesExactTwo_turingUpward c) hnull
  simpa only [seqOracle_def, seqToSet_setToSeq] using hB

end BoundedHindman.Separation
