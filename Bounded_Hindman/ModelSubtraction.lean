import Bounded_Hindman.ArithDefinability

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

noncomputable def modelSub (a b : M) : M :=
  if h : b ≤ a then Classical.choose (exists_add_of_le h) else 0

theorem add_modelSub_of_le {a b : M} (h : b ≤ a) : b + modelSub a b = a := by
  simp only [modelSub, dite_eq_left h]
  exact (Classical.choose_spec (exists_add_of_le h)).symm

theorem modelSub_of_lt {a b : M} (h : a < b) : modelSub a b = 0 := by
  simp only [modelSub, dite_eq_right (not_le.mpr h)]

theorem modelSub_eq_of_add {a b c : M} (h : a = b + c) : modelSub a b = c := by
  have hb : b ≤ a := h.symm ▸ le_self_add
  exact add_left_cancel ((add_modelSub_of_le hb).trans h)

@[simp] theorem modelSub_add_left (a b : M) : modelSub (a + b) a = b :=
  modelSub_eq_of_add rfl

@[simp] theorem modelSub_zero (a : M) : modelSub a 0 = a :=
  modelSub_eq_of_add (zero_add a).symm

theorem modelSub_le (a b : M) : modelSub a b ≤ a := by
  by_cases h : b ≤ a
  · exact (le_add_self : modelSub a b ≤ b + modelSub a b).trans_eq (add_modelSub_of_le h)
  · rw [modelSub_of_lt (not_le.mp h)]
    exact zero_le

theorem modelSub_add_right_of_le {a b : M} (h : b ≤ a) (t : M) :
    modelSub (a + t) b = modelSub a b + t := by
  apply modelSub_eq_of_add
  rw [← add_assoc, add_modelSub_of_le h]

theorem modelSub_eq_iff {a b c : M} :
    modelSub a b = c ↔ (b ≤ a ∧ a = b + c) ∨ (a < b ∧ c = 0) := by
  constructor
  · intro hc
    by_cases h : b ≤ a
    · exact Or.inl ⟨h, by rw [← hc]; exact (add_modelSub_of_le h).symm⟩
    · exact Or.inr ⟨not_le.mp h, hc.symm.trans (modelSub_of_lt (not_le.mp h))⟩
  · rintro (⟨_, hc⟩ | ⟨hab, rfl⟩)
    · exact modelSub_eq_of_add hc
    · exact modelSub_of_lt hab

namespace ArithFunction

theorem modelSub_primitive :
    ArithFunction S (fun v : Fin 2 → M ↦ modelSub (v 0) (v 1)) := by
  have hR : ArithDefinable S (fun v : Fin 3 → M ↦
      (v 1 ≤ v 0 ∧ v 0 = v 1 + v 2) ∨ (v 0 < v 1 ∧ v 2 = 0)) :=
    (((ArithFunction.var 1).le (ArithFunction.var 0)).and
      ((ArithFunction.var 0).eq ((ArithFunction.var 1).add (ArithFunction.var 2)))).or
      (((ArithFunction.var 0).lt (ArithFunction.var 1)).and
        ((ArithFunction.var 2).eq (ArithFunction.const 0)))
  exact hR.congr (fun v ↦ modelSub_eq_iff.symm)

theorem modelSub {n : ℕ} {f g : (Fin n → M) → M}
    (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithFunction S (fun v ↦ BoundedHindman.modelSub (f v) (g v)) :=
  (modelSub_primitive.comp ![f, g]
    (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

end ArithFunction

end BoundedHindman
