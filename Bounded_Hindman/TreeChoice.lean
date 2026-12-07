import Bounded_Hindman.CofinalTrees
import Bounded_Hindman.ArithRecursion

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace WordTree

theorem live_empty (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (hU : T.UnboundedLengths) : T.Live (mPair 0 0) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [isCodedSeqM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨by rw [mul_zero, exp2_zero]; exact zero_lt_one,
      fun i hi ↦ (not_lt_of_ge zero_le hi).elim⟩
  · obtain ⟨q, hq, hn⟩ := hU n
    refine ⟨q, hq, hn, fun i hi _ ↦ ?_⟩
    rw [mUnpair1_mPair hI0] at hi
    exact (not_lt_of_ge zero_le hi).elim

theorem exists_live_extension (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {p : M} (hp : T.Live p) :
    ∃ q : M, T.Live q ∧ mUnpair1 q = mUnpair1 p + 1 ∧ IsSeqPrefixM K p q := by
  obtain ⟨w, hw, hwp⟩ := T.exists_path_of_live hACA hp
  obtain ⟨c, hc, _⟩ := hw (mUnpair1 p + 1)
  have hq : IsCodedSeqM r K (mPair (mUnpair1 p + 1) c) := hc.isCodedSeq hACA.1.1.1
  refine ⟨mPair (mUnpair1 p + 1) c,
    T.live_of_path hACA hq hw ((nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2),
    mUnpair1_mPair hACA.1.1.1 _ _, ?_⟩
  rw [isSeqPrefixM_iff, mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
  exact ⟨le_of_lt (ExpArith.lt_add_one _), fun i hi ↦ (hwp i hi).trans
    (hc.2 i (hi.trans (ExpArith.lt_add_one _))).symm⟩

end WordTree

namespace WordTreeFamily

theorem live_definable (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : WordTreeFamily M S r K) {n : ℕ}
    {i p : (Fin n → M) → M} (hi : ArithFunction S i) (hp : ArithFunction S p) :
    ArithDefinable S (fun v ↦ (F (i v)).Live (p v)) := by
  have hq : ArithFunction S (fun v : Fin (n + 2) → M ↦ v (Fin.last (n + 1))) :=
    ArithFunction.var _
  have hbound : ArithFunction S (fun v : Fin (n + 2) → M ↦ v (Fin.last n).castSucc) :=
    ArithFunction.var _
  have hi' := hi.reindex (fun j ↦ j.castSucc.castSucc)
  have hp' := hp.reindex (fun j ↦ j.castSucc.castSucc)
  have hmem := F.member_definable hI0 hi' hq
  have hlen := hbound.le (ArithFunction.mUnpair1 hI0 hq)
  have hcomp := ArithDefinable.nodeCompatible hI0 (ArithFunction.const K) hp' hq
  have hvalid := ArithDefinable.codedSeq hI0
    (ArithFunction.const r) (ArithFunction.const K) hp
  exact (hvalid.and (hmem.and (hlen.and hcomp)).ex.all).congr (fun v ↦ by
    have hv (x y : M) :
        Fin.snoc (Fin.snoc v x) y ∘ (fun j ↦ j.castSucc.castSucc) = v := by
      ext j
      simp only [Function.comp_apply, Fin.snoc_castSucc]
    simp only [WordTree.Live, Fin.snoc_castSucc, Fin.snoc_last, hv])

theorem exists_path_family (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (hU : ∀ i : M, (F i).UnboundedLengths) :
    ∃ W : CodedWordFamily M S r, ∀ i : M, (F i).HasPath (W i) := by
  classical
  let R : (Fin 3 → M) → Prop := fun v ↦
    ((F (v 0)).Live (v 1) ∧ (F (v 0)).Live (v 2) ∧
      mUnpair1 (v 2) = mUnpair1 (v 1) + 1 ∧ IsSeqPrefixM K (v 1) (v 2)) ∨
    (¬ (F (v 0)).Live (v 1) ∧ v 2 = v 1)
  have hR : ArithDefinable S R := by
    have hprev : ArithDefinable S (fun v : Fin 3 → M ↦ (F (v 0)).Live (v 1)) :=
      F.live_definable hACA.1.1.1 (.var 0) (.var 1)
    have hnext : ArithDefinable S (fun v : Fin 3 → M ↦ (F (v 0)).Live (v 2)) :=
      F.live_definable hACA.1.1.1 (.var 0) (.var 2)
    have hlen : ArithDefinable S (fun v : Fin 3 → M ↦
        mUnpair1 (v 2) = mUnpair1 (v 1) + 1) :=
      (ArithFunction.mUnpair1 hACA.1.1.1 (.var 2)).eq
        ((ArithFunction.mUnpair1 hACA.1.1.1 (.var 1)).add (.const 1))
    have hprefix : ArithDefinable S (fun v : Fin 3 → M ↦ IsSeqPrefixM K (v 1) (v 2)) :=
      ArithDefinable.seqPrefix hACA.1.1.1 (.const K) (.var 1) (.var 2)
    exact (hprev.and (hnext.and (hlen.and hprefix))).or
      (hprev.not.and ((ArithFunction.var 2).eq (.var 1)))
  have htot (v : Fin 2 → M) : ∃ q : M, R (Fin.snoc v q) := by
    by_cases hp : (F (v 0)).Live (v 1)
    · obtain ⟨q, hq⟩ := (F (v 0)).exists_live_extension hACA hp
      exact ⟨q, Or.inl ⟨hp, hq⟩⟩
    · exact ⟨v 1, Or.inr ⟨hp, rfl⟩⟩
  obtain ⟨next, hnext, hnext_spec⟩ := hR.exists_least_function hACA htot
  have hnext_good (a p : M) (hp : (F a).Live p) :
      (F a).Live (next ![a, p]) ∧ mUnpair1 (next ![a, p]) = mUnpair1 p + 1 ∧
      IsSeqPrefixM K p (next ![a, p]) := by
    have h := (hnext_spec ![a, p]).1
    change ((F a).Live p ∧ (F a).Live (next ![a, p]) ∧
      mUnpair1 (next ![a, p]) = mUnpair1 p + 1 ∧ IsSeqPrefixM K p (next ![a, p])) ∨
      (¬ (F a).Live p ∧ next ![a, p] = p) at h
    exact h.elim (fun hg ↦ hg.2) (fun hg ↦ (hg.1 hp).elim)
  have hstep : ArithFunction S (fun v : Fin 3 → M ↦ next ![v 0, v 2]) := by
    exact (hnext.reindex ![0, 2]).congr (fun v ↦ by congr 1; ext i; fin_cases i <;> rfl)
  obtain ⟨u, huArith, hu0, hus⟩ := exists_arith_recursion_family hACA
    (fun a _ p ↦ next ![a, p]) hstep (fun _ ↦ mPair 0 0) (.const _)
  have hu_a (a : M) : ArithFunction S (fun v : Fin 1 → M ↦ u a (v 0)) := by
    exact (huArith.comp ![(fun _ : Fin 1 → M ↦ a), (fun v : Fin 1 → M ↦ v 0)]
      (fun j ↦ by fin_cases j; exact .const a; exact .var 0)).congr (fun _ ↦ rfl)
  have hinv (a n : M) : mUnpair1 (u a n) = n ∧ (F a).Live (u a n) := by
    have hP : ArithDefinable S (fun v : Fin 1 → M ↦
        mUnpair1 (u a (v 0)) = v 0 ∧ (F a).Live (u a (v 0))) :=
      ((ArithFunction.mUnpair1 hACA.1.1.1 (hu_a a)).eq (.var 0)).and
        ((F a).live_definable hACA.1.1.1 (hu_a a))
    apply hP.induction hACA ?_ ?_ n
    · change mUnpair1 (u a 0) = 0 ∧ (F a).Live (u a 0)
      rw [hu0, mUnpair1_mPair hACA.1.1.1]
      exact ⟨rfl, (F a).live_empty hACA.1.1.1 (hU a)⟩
    · intro j hj
      change mUnpair1 (u a (j + 1)) = j + 1 ∧ (F a).Live (u a (j + 1))
      have hn := hnext_good a (u a j) hj.2
      rw [hus]
      exact ⟨hn.2.1.trans (congrArg (fun x : M ↦ x + 1) hj.1), hn.1⟩
  have hsuccessor (a n : M) : IsSeqPrefixM K (u a n) (u a (n + 1)) := by
    rw [hus]
    exact (hnext_good a (u a n) (hinv a n).2).2.2
  have hchain (a n m : M) (hnm : n ≤ m) : IsSeqPrefixM K (u a n) (u a m) := by
    have hP : ArithDefinable S (fun v : Fin 1 → M ↦
        n ≤ v 0 → IsSeqPrefixM K (u a n) (u a (v 0))) :=
      ((ArithFunction.const n).le (.var 0)).imp
        (ArithDefinable.seqPrefix hACA.1.1.1 (.const K) (.const (u a n)) (hu_a a))
    apply hP.induction hACA ?_ ?_ m hnm
    · intro hn
      have hn0 : n = 0 := le_antisymm hn zero_le
      rw [hn0]
      exact seqPrefix_refl _ _
    · intro j hj hnj
      by_cases heq : n = j + 1
      · rw [heq]
        exact seqPrefix_refl _ _
      · exact seqPrefix_trans (hj (lt_add_one_iff.mp (lt_of_le_of_ne hnj heq)))
          (hsuccessor a j)
  let w : M → M → M := fun a n ↦ seqAt K (mUnpair2 (u a (n + 1))) n
  have hwArith : ArithFunction S (fun v : Fin 2 → M ↦ w (v 0) (v 1)) := by
    have hidx : ArithFunction S (fun v : Fin 2 → M ↦ u (v 0) (v 1 + 1)) :=
      (huArith.comp ![(fun v : Fin 2 → M ↦ v 0), (fun v : Fin 2 → M ↦ v 1 + 1)]
        (fun j ↦ by fin_cases j; exact .var 0; exact (ArithFunction.var 1).add (.const 1))).congr
          (fun _ ↦ rfl)
    exact ArithFunction.seqAt hACA.1.1.1 (.const K)
      (ArithFunction.mUnpair2 hACA.1.1.1 hidx) (.var 1)
  have hwCode (a : M) : IsCodedFun M S (w a) := by
    have h := hwArith.comp ![(fun _ : Fin 1 → M ↦ a), (fun v : Fin 1 → M ↦ v 0)]
      (fun j ↦ by fin_cases j; exact .const a; exact .var 0)
    exact (h.congr (fun _ ↦ rfl)).isCodedFun hACA
  have hwBound (a n : M) : w a n < r := by
    exact (hinv a (n + 1)).2.1.2 n (by rw [(hinv a (n + 1)).1]; exact ExpArith.lt_add_one n)
  let W : CodedWordFamily M S r := ⟨fun a ↦ ⟨w a, hwCode a, hwBound a⟩, hwArith⟩
  refine ⟨W, fun a n ↦ ?_⟩
  refine ⟨mUnpair2 (u a n), ⟨?_, ?_⟩, ?_⟩
  · simpa only [(hinv a n).1] using (hinv a n).2.1.1
  · intro j hj
    have hprefix := hchain a (j + 1) n (add_one_le_iff.mpr hj)
    exact (hprefix.2 j (by rw [(hinv a (j + 1)).1]; exact ExpArith.lt_add_one j)).symm
  · have hmem := (F a).mem_of_live hACA (hinv a n).2
    have heq := mPair_mUnpair hACA.1.1.1 (u a n)
    rw [(hinv a n).1] at heq
    rw [heq]
    exact hmem

end WordTreeFamily

end BoundedHindman
