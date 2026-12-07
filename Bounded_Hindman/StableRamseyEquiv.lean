import Bounded_Hindman.StableRamseyDefs

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def PairStable (f : M → M → Bool) : Prop :=
  ∀ a : M, ∃ e : Bool, ∃ s : M,
    ∀ b : M, a < b → s ≤ b → f a b = e

theorem stable_iff_pairStable (f : M → M → Bool) :
    Stable f ↔ PairStable f := by
  constructor
  · intro h a
    obtain ⟨e, s, hs⟩ := h a
    exact ⟨e, s, fun b _ hb ↦ hs b hb⟩
  · intro h a
    obtain ⟨e, s, hs⟩ := h a
    refine ⟨e, max s (a + 1), fun b hb ↦ ?_⟩
    exact hs b (lt_of_lt_of_le (ExpArith.lt_add_one a)
      ((le_max_right _ _).trans hb)) ((le_max_left _ _).trans hb)

theorem modelsSRTTwo_iff_pair_formulation :
    ModelsSRTTwo M S ↔
      ∀ f : M → M → Bool, arraySet f ∈ S → PairStable f →
        ∃ H ∈ S, Unbounded H ∧ ∃ e : Bool,
          ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = e := by
  constructor
  · intro h f hf hstable
    exact h f hf ((stable_iff_pairStable f).mpr hstable)
  · intro h f hf hstable
    exact h f hf ((stable_iff_pairStable f).mp hstable)

theorem modelsDTwo_of_modelsSRTTwo
    (hSRT : ModelsSRTTwo M S) : ModelsDTwo M S := by
  intro f hf hstable
  obtain ⟨H, hH, hU, e, hhom⟩ := hSRT f hf hstable
  refine ⟨H, hH, hU, e, fun a ha ↦ ?_⟩
  obtain ⟨d, t, ht⟩ := hstable a
  obtain ⟨b, hb, hab⟩ := hU (max a t)
  have hab' : a < b := lt_of_le_of_lt (le_max_left _ _) hab
  have htb : t ≤ b := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hab)
  have hde : d = e := (ht b htb).symm.trans (hhom a ha b hb hab')
  exact ⟨t, fun s hs ↦ (ht s hs).trans hde⟩

end BoundedHindman
