import Bounded_Hindman.CodedWords

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace CodedWord

noncomputable def toBool (w : CodedWord M S (2 : M)) (x : M) : Bool := by
  classical
  exact decide (w x = 1)

@[simp] theorem toBool_true_iff (w : CodedWord M S (2 : M)) (x : M) :
    w.toBool x = true ↔ w x = 1 := by
  classical
  simp [toBool]

theorem toBool_mem (hACA : ModelsACA0 M S) (w : CodedWord M S (2 : M)) :
    bitSet w.toBool ∈ S := by
  have h := ((ArithFunction.of_isCodedFun hACA.1.1.1 w.coded).eq
    (ArithFunction.const 1)).comprehension hACA
  simpa only [bitSet, toBool_true_iff, Matrix.cons_val_zero] using h

noncomputable def ofBool (hACA : ModelsACA0 M S) (f : M → Bool)
    (hf : bitSet f ∈ S) : CodedWord M S (2 : M) where
  val x := if f x = true then 1 else 0
  coded := by
    classical
    have hP : ArithDefinable S (fun v : Fin 1 → M ↦ f (v 0) = true) :=
      ArithDefinable.mem hf 0
    exact (ArithFunction.ite hP (ArithFunction.const 1)
      (ArithFunction.const 0)).isCodedFun hACA
  bound x := by
    split_ifs <;> norm_num

@[simp] theorem ofBool_apply (hACA : ModelsACA0 M S) (f : M → Bool)
    (hf : bitSet f ∈ S) (x : M) :
    ofBool hACA f hf x = if f x = true then 1 else 0 := rfl

@[simp] theorem toBool_ofBool (hACA : ModelsACA0 M S) (f : M → Bool)
    (hf : bitSet f ∈ S) (x : M) : (ofBool hACA f hf).toBool x = f x := by
  cases hx : f x <;> simp [toBool, ofBool_apply, hx]

theorem eq_zero_or_one (w : CodedWord M S (2 : M)) (x : M) : w x = 0 ∨ w x = 1 := by
  have hle : w x ≤ 1 := ExpArith.lt_add_one_iff.mp (by simpa using w.bound x)
  rcases lt_or_eq_of_le hle with hlt | heq
  · left
    exact le_antisymm (ExpArith.lt_add_one_iff.mp (by simpa using hlt)) zero_le
  · exact Or.inr heq

@[simp] theorem ofBool_toBool_apply (hACA : ModelsACA0 M S)
    (w : CodedWord M S (2 : M)) (x : M) :
    ofBool hACA w.toBool (w.toBool_mem hACA) x = w x := by
  rcases w.eq_zero_or_one x with hx | hx <;> simp [ofBool_apply, toBool, hx]

end CodedWord

end BoundedHindman
