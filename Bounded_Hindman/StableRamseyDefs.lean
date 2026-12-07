import Bounded_Hindman.ModelPrinciples

namespace BoundedHindman

def ModelsSRTTwo (M : Type*) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ f : M → M → Bool, arraySet f ∈ S → Stable f →
    ∃ H ∈ S, Unbounded H ∧ ∃ e : Bool,
      ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = e

end BoundedHindman
