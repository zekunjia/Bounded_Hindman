import Bounded_Hindman.DTwoLatest

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def keyBoundTerm {m : ℕ} (i s : L2Term m) : L2Term m :=
  .add (.mul (.add i s) (.add (.add i s) .one)) (.mul (.natLit 2) s)

theorem eval_keyBoundTerm {m : ℕ} (i s : L2Term m) (v : Fin m → M) :
    (keyBoundTerm i s).eval v =
      (i.eval v + s.eval v) * (i.eval v + s.eval v + 1) + 2 * s.eval v := by
  simp only [keyBoundTerm, L2Term.eval_add, L2Term.eval_mul,
    L2Term.eval_one, L2Term.eval_natLit]
  norm_num

theorem pair_le_keyBound (hI0 : ModelsISigma 0 M S) (i s : M) :
    mPair i s ≤ (i + s) * (i + s + 1) + 2 * s := by
  have hform := (mPair_eq_iff hI0).mp (rfl : mPair i s = mPair i s)
  have hle : mPair i s ≤ 2 * mPair i s := by
    calc mPair i s ≤ mPair i s + mPair i s := le_self_add
         _ = 2 * mPair i s := by ring
  exact hform ▸ hle

def keyGraphFormula {m : ℕ} (i s y : L2Term m) : L2Formula m 1 :=
  .bdExLe (keyBoundTerm i s) (.and
    (mPairEqFormula i.lift s.lift (.var (Fin.last m)))
    (mPairMemFormula 0 (.var (Fin.last m)) y.lift))

theorem isSigma0_keyGraphFormula {m : ℕ} (i s y : L2Term m) :
    (keyGraphFormula i s y).IsSigma0 :=
  .bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) (isSigma0_mPairMemFormula _ _ _))

theorem holds_keyGraphFormula_iff (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) {m : ℕ} (i s y : L2Term m) (v : Fin m → M) :
    (keyGraphFormula i s y).Holds v
      ![codedGraph (fun p ↦ key (mUnpair1 p) (mUnpair2 p))] ↔
      key (i.eval v) (s.eval v) = y.eval v := by
  simp only [keyGraphFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, holds_mPairMemFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Matrix.cons_val_zero,
    eval_keyBoundTerm, pair_mem_codedGraph_iff hI0]
  constructor
  · rintro ⟨p, _, hp, hkey⟩
    simpa only [← hp, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hkey
  · intro h
    refine ⟨mPair (i.eval v) (s.eval v), pair_le_keyBound hI0 _ _, rfl, ?_⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using h

theorem exists_key_code (hRCA : ModelsRCA0 M S) {k : M}
    (D : BoundedKeyApproximation M S k) (s : M) :
    ∃ V C : M, C < exp2 (V * k) ∧ ∀ i < k, seqAt V C i = D.key i s := by
  let V := (k + s) * (k + s + 1) + 2 * s
  let φ : L2Formula 3 1 := keyGraphFormula (.var 1) (.var 0) (.var 2)
  have hev (i y : M) : φ.Holds (Fin.snoc (Fin.snoc ![s] i) y)
      ![codedGraph (fun p ↦ D.key (mUnpair1 p) (mUnpair2 p))] ↔ D.key i s = y :=
    holds_keyGraphFormula_iff hRCA.1.1 D.key _ _ _ _
  obtain ⟨C, hC, hget⟩ := exists_seq_code_of_isigma0 hRCA.1.1 φ
    (isSigma0_keyGraphFormula _ _ _) ![s]
    ![codedGraph (fun p ↦ D.key (mUnpair1 p) (mUnpair2 p))]
    (fun j ↦ by fin_cases j; exact D.key_coded) V k (by
      intro i hi
      exact ⟨D.key i s, (D.key_bound i hi s).trans_lt (lt_exp2 V), (hev i _).mpr rfl⟩)
  exact ⟨V, C, hC, fun i hi ↦ ((hev i _).mp (hget i hi)).symm⟩

end BoundedHindman.DTwoBounding
