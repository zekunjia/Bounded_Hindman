import Bounded_Hindman.SeparationRainbowOrbit
import Bounded_Hindman.SeparationRainbowSequence
import Bounded_Hindman.SeparationIncreasingRange

namespace BoundedHindman.Separation

open scoped Computability

theorem exists_rainbow_computableIn (Z : Set ℕ) (f : PairColoring)
    (hf : ComputableIn {Z.oracle} f) (h2 : TwoBounded f)
    (g : ℕ → ℕ) (hg : Computability.IsDNCRelativeTo Z.jump g) :
    ∃ R : Set ℕ, R.Infinite ∧ Rainbow f R ∧
      R.oracle ≤ᵀ (Z.turingJoin (cantorGraph g)).oracle := by
  obtain ⟨L, a, ha, hnext, hV⟩ := exists_computable_rainbow_states Z f hf h2 g hg
  obtain ⟨hmono, hrain⟩ := rainbow_sequence_of_viable_states f L a hnext hV
  exact ⟨Set.range a, Set.infinite_range_of_injective hmono.injective, hrain,
    turingReducible_range_of_strictMono hmono ha⟩

end BoundedHindman.Separation
