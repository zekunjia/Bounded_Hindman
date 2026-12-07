import Bounded_Hindman.BinaryWords
import Bounded_Hindman.OccurrenceReflection

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def doubledSet (H : Set M) : Set M := {x | ∃ h ∈ H, x = 2 * h}

theorem doubledSet_mem (hACA : ModelsACA0 M S) {H : Set M} (hH : H ∈ S) :
    doubledSet H ∈ S := by
  have hP : ArithDefinable S (fun v : Fin 2 → M ↦ v 1 ∈ H ∧ v 0 = 2 * v 1) :=
    (ArithDefinable.mem hH 1).and
      ((ArithFunction.var 0).eq ((ArithFunction.const 2).mul (ArithFunction.var 1)))
  exact hP.ex.comprehension hACA

theorem doubledSet_unbounded {H : Set M} (hH : Unbounded H) :
    Unbounded (doubledSet H) := by
  intro B
  obtain ⟨h, hh, hBh⟩ := hH B
  refine ⟨2 * h, ⟨h, hh, rfl⟩, hBh.trans_le ?_⟩
  simpa only [two_mul] using (le_self_add : h ≤ h + h)

theorem doubledSet_homogeneous (c : M → Bool) {H : Set M} {e : Bool}
    (hH : Homogeneous (fun x ↦ c (2 * x)) H e) : Homogeneous c (doubledSet H) e := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨h, hh, rfl⟩
    exact mul_pos ExpArith.two_pos (hH.1 h hh)
  · rintro x ⟨h, hh, rfl⟩
    exact hH.2.1 h hh
  · rintro x ⟨h, hh, rfl⟩ y ⟨k, hk, rfl⟩ hlt
    have hhk : h < k := by
      apply lt_of_not_ge
      intro hkh
      exact (not_le.mpr hlt) (mul_le_mul_of_nonneg_left hkh zero_le)
    simpa only [mul_add] using hH.2.2 h hh k hk hhk

theorem ordinary_solution_of_even (hACA : ModelsACA0 M S) (c : M → Bool)
    (h : HasOrdinarySolution S (fun x ↦ c (2 * x))) : HasOrdinarySolution S c := by
  obtain ⟨H, hH, hHu, e, he⟩ := h
  exact ⟨doubledSet H, doubledSet_mem hACA hH, doubledSet_unbounded hHu,
    e, doubledSet_homogeneous c he⟩

end BoundedHindman
