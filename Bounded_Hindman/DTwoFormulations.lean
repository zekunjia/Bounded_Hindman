import Bounded_Hindman.DTwoApproximation

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def ModelsDeltaTwoSubset (M : Type*) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ (m k : ℕ) (φ ψ : L2Formula (m + 1) k), φ.IsSigma 2 → ψ.IsSigma 2 →
    ∀ (v : Fin m → M) (P : Fin k → Set M), (∀ j, P j ∈ S) →
      (∀ a : M, φ.Holds (Fin.snoc v a) P ↔ ¬ ψ.Holds (Fin.snoc v a) P) →
      ∃ G ∈ S, Unbounded G ∧
        ((∀ a ∈ G, φ.Holds (Fin.snoc v a) P) ∨
          (∀ a ∈ G, ψ.Holds (Fin.snoc v a) P))

namespace DTwoApproximation

def limitFormula (e : Bool) : L2Formula 1 1 :=
  let C : L2Formula 3 1 := ExpArith.mPairMemFormula 0 (.var 0) (.var 2)
  ((L2Formula.imp (.le (.var 1) (.var 2)) (if e then C else C.not)).all).ex

theorem isSigmaTwo_limitFormula (e : Bool) : (limitFormula e).IsSigma 2 := by
  cases e
  · exact .ex (.of_isPi (.all_isSigma0
      (.imp (.le _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _).not)))
  · exact .ex (.of_isPi (.all_isSigma0
      (.imp (.le _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _))))

theorem holds_limitFormula_iff (hI0 : ModelsISigma 0 M S)
    (f : M → M → Bool) (e : Bool) (a : M) :
    (limitFormula e).Holds (Fin.snoc Fin.elim0 a) ![arraySet f] ↔
      ∃ t : M, ∀ s : M, t ≤ s → f a s = e := by
  cases e <;>
    simp only [limitFormula, Bool.false_eq_true, ite_false, ite_true,
      L2Formula.holds_ex, L2Formula.holds_all, L2Formula.holds_imp,
      L2Formula.holds_le, L2Formula.holds_not,
      ExpArith.holds_mPairMemFormula_iff hI0, L2Term.eval_var,
      Matrix.cons_val_zero, pair_mem_arraySet_iff hI0]
  exact exists_congr (fun _ ↦ forall_congr' (fun _ ↦
    imp_congr_right (fun _ ↦ Bool.eq_false_iff.symm)))
  rfl

end DTwoApproximation

theorem modelsDTwo_of_modelsDeltaTwoSubset (hRCA : ModelsRCA0 M S)
    (hSub : ModelsDeltaTwoSubset M S) : ModelsDTwo M S := by
  intro f hf hstable
  let φ := DTwoApproximation.limitFormula true
  let ψ := DTwoApproximation.limitFormula false
  have hφ (a : M) : φ.Holds (Fin.snoc Fin.elim0 a) ![arraySet f] ↔
      ∃ t : M, ∀ s : M, t ≤ s → f a s = true :=
    DTwoApproximation.holds_limitFormula_iff hRCA.1.1 f true a
  have hψ (a : M) : ψ.Holds (Fin.snoc Fin.elim0 a) ![arraySet f] ↔
      ∃ t : M, ∀ s : M, t ≤ s → f a s = false :=
    DTwoApproximation.holds_limitFormula_iff hRCA.1.1 f false a
  have hcomp (a : M) : φ.Holds (Fin.snoc Fin.elim0 a) ![arraySet f] ↔
      ¬ ψ.Holds (Fin.snoc Fin.elim0 a) ![arraySet f] := by
    rw [hφ, hψ]
    constructor
    · rintro ⟨t, ht⟩ ⟨u, hu⟩
      exact Bool.false_ne_true ((hu (max t u) (le_max_right _ _)).symm.trans
        (ht _ (le_max_left _ _)))
    · intro hn
      obtain ⟨e, t, ht⟩ := hstable a
      cases e with
      | false => exact False.elim (hn ⟨t, ht⟩)
      | true => exact ⟨t, ht⟩
  obtain ⟨G, hG, hU, hside⟩ := hSub 0 1 φ ψ
    (DTwoApproximation.isSigmaTwo_limitFormula true)
    (DTwoApproximation.isSigmaTwo_limitFormula false)
    Fin.elim0 ![arraySet f] (fun j ↦ by fin_cases j; exact hf) hcomp
  refine ⟨G, hG, hU, ?_⟩
  rcases hside with hside | hside
  · exact ⟨true, fun a ha ↦ (hφ a).mp (hside a ha)⟩
  · exact ⟨false, fun a ha ↦ (hψ a).mp (hside a ha)⟩

theorem modelsDTwo_iff_modelsDeltaTwoSubset (hRCA : ModelsRCA0 M S) :
    ModelsDTwo M S ↔ ModelsDeltaTwoSubset M S := by
  constructor
  · intro hD m k φ ψ hφ hψ v P hP hcomp
    exact modelsDTwo_subset_of_complementary_sigmaTwo hRCA hD φ ψ hφ hψ v P hP hcomp
  · exact modelsDTwo_of_modelsDeltaTwoSubset hRCA

end BoundedHindman
