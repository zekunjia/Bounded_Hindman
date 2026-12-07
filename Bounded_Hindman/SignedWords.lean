import Bounded_Hindman.CodedProducts
import Bounded_Hindman.ModelSubtraction

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def SignedCoherent {r : M} (w : CodedWord M S r) : Prop :=
  ∀ a b c d : M, a + d = c + b → w (mPair a b) = w (mPair c d)

namespace SignedWords

noncomputable def positiveShift (hI0 : ModelsISigma 0 M S) : ReindexAction M S where
  idx n p := mPair (mUnpair1 p + n) (mUnpair2 p)
  idx_arith := ArithFunction.mPair hI0
    ((ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)).add (ArithFunction.var 0))
    (ArithFunction.mUnpair2 hI0 (ArithFunction.var 1))
  idx_zero p := by simp only [add_zero, mPair_mUnpair hI0]
  idx_add n m p := by simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0, add_assoc]
  bound n L := rowBound (L + n) L
  bound_arith := ArithFunction.rowBound
    ((ArithFunction.var 1).add (ArithFunction.var 0)) (ArithFunction.var 1)
  idx_lt_bound n L p hp := mPair_lt_rowBound_of_le hI0
    (add_le_add ((mUnpair1_le_self hI0 p).trans (le_of_lt hp)) le_rfl)
    ((mUnpair2_le_self hI0 p).trans (le_of_lt hp))

noncomputable def negativeShift (hI0 : ModelsISigma 0 M S) : ReindexAction M S where
  idx n p := mPair (mUnpair1 p) (mUnpair2 p + n)
  idx_arith := ArithFunction.mPair hI0
    (ArithFunction.mUnpair1 hI0 (ArithFunction.var 1))
    ((ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)).add (ArithFunction.var 0))
  idx_zero p := by simp only [add_zero, mPair_mUnpair hI0]
  idx_add n m p := by simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0, add_assoc]
  bound n L := rowBound L (L + n)
  bound_arith := ArithFunction.rowBound (ArithFunction.var 1)
    ((ArithFunction.var 1).add (ArithFunction.var 0))
  idx_lt_bound n L p hp := mPair_lt_rowBound_of_le hI0
    ((mUnpair1_le_self hI0 p).trans (le_of_lt hp))
    (add_le_add ((mUnpair2_le_self hI0 p).trans (le_of_lt hp)) le_rfl)

@[simp] theorem positive_idx_pair (hI0 : ModelsISigma 0 M S) (n a b : M) :
    (positiveShift hI0).idx n (mPair a b) = mPair (a + n) b := by
  simp only [positiveShift, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

@[simp] theorem negative_idx_pair (hI0 : ModelsISigma 0 M S) (n a b : M) :
    (negativeShift hI0).idx n (mPair a b) = mPair a (b + n) := by
  simp only [negativeShift, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

noncomputable def shift (hACA : ModelsACA0 M S) {r : M}
    (n m : M) (w : CodedWord M S r) : CodedWord M S r :=
  (positiveShift hACA.1.1.1).act hACA n ((negativeShift hACA.1.1.1).act hACA m w)

@[simp] theorem shift_apply_pair (hACA : ModelsACA0 M S) {r : M}
    (n m : M) (w : CodedWord M S r) (a b : M) :
    shift hACA n m w (mPair a b) = w (mPair (a + n) (b + m)) := by
  simp only [shift, ReindexAction.act_apply, positiveShift, negativeShift,
    mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]

@[simp] theorem shift_zero (hACA : ModelsACA0 M S) {r : M}
    (w : CodedWord M S r) : shift hACA 0 0 w = w := by
  simp only [shift, ReindexAction.act_zero]

theorem shift_add (hACA : ModelsACA0 M S) {r : M} (n m u v : M)
    (w : CodedWord M S r) :
    shift hACA (n + u) (m + v) w = shift hACA n m (shift hACA u v w) := by
  apply CodedWord.ext
  intro p
  conv_lhs => rw [← mPair_mUnpair hACA.1.1.1 p]
  conv_rhs => rw [← mPair_mUnpair hACA.1.1.1 p]
  simp only [shift_apply_pair, add_assoc]

theorem coherent_shift (hACA : ModelsACA0 M S) {r : M}
    {w : CodedWord M S r} (hw : SignedCoherent w) (n m : M) :
    SignedCoherent (shift hACA n m w) := by
  intro a b c d h
  simp only [shift_apply_pair]
  apply hw
  calc
    (a + n) + (d + m) = (a + d) + (n + m) := by ring
    _ = (c + b) + (n + m) := by rw [h]
    _ = (c + n) + (b + m) := by ring

theorem shift_cancel (hACA : ModelsACA0 M S) {r : M}
    {w : CodedWord M S r} (hw : SignedCoherent w) (n m : M) :
    shift hACA n m (shift hACA m n w) = w := by
  apply CodedWord.ext
  intro p
  conv_lhs => rw [← mPair_mUnpair hACA.1.1.1 p]
  conv_rhs => rw [← mPair_mUnpair hACA.1.1.1 p]
  simp only [shift_apply_pair]
  apply hw
  ring

noncomputable def tailMap (hI0 : ModelsISigma 0 M S) (a b : M) : CodedReindexMap M S where
  idx i := mPair (a + i) b
  idx_arith := ArithFunction.mPair hI0
    ((ArithFunction.const a).add (ArithFunction.var 0)) (ArithFunction.const b)
  bound L := rowBound (a + L) b
  bound_arith := ArithFunction.rowBound
    ((ArithFunction.const a).add (ArithFunction.var 0)) (ArithFunction.const b)
  idx_lt_bound _L _i hi := mPair_lt_rowBound_of_le hI0
    (add_le_add le_rfl (le_of_lt hi)) le_rfl

noncomputable def tail (hACA : ModelsACA0 M S) {r : M}
    (a b : M) (w : CodedWord M S r) : CodedWord M S r :=
  (tailMap hACA.1.1.1 a b).act hACA w

@[simp] theorem tail_apply (hACA : ModelsACA0 M S) {r : M}
    (a b : M) (w : CodedWord M S r) (i : M) :
    tail hACA a b w i = w (mPair (a + i) b) := rfl

theorem tailMap_semiconjugates (hI0 : ModelsISigma 0 M S) (a b : M) :
    (tailMap hI0 a b).Semiconjugates (positiveShift hI0) ReindexAction.oneSidedShift := by
  intro n i
  change (positiveShift hI0).idx n (mPair (a + i) b) = mPair (a + (n + i)) b
  rw [positive_idx_pair hI0]
  congr 1
  ac_rfl

def CoherentNode (K p : M) : Prop :=
  ∀ a b c d : M, mPair a b < mUnpair1 p → mPair c d < mUnpair1 p →
    a + d = c + b →
      seqAt K (mUnpair2 p) (mPair a b) = seqAt K (mUnpair2 p) (mPair c d)

theorem coherentNode_arith (hI0 : ModelsISigma 0 M S) (K : M) :
    ArithDefinable S (fun v : Fin 1 → M ↦ CoherentNode K (v 0)) := by
  have hab : ArithFunction S (fun v : Fin 5 → M ↦ mPair (v 1) (v 2)) :=
    ArithFunction.mPair hI0 (ArithFunction.var 1) (ArithFunction.var 2)
  have hcd : ArithFunction S (fun v : Fin 5 → M ↦ mPair (v 3) (v 4)) :=
    ArithFunction.mPair hI0 (ArithFunction.var 3) (ArithFunction.var 4)
  have hlen := ArithFunction.mUnpair1 hI0 (ArithFunction.var (0 : Fin 5))
  have hcode := ArithFunction.mUnpair2 hI0 (ArithFunction.var (0 : Fin 5))
  have heq : ArithDefinable S (fun v : Fin 5 → M ↦ v 1 + v 4 = v 3 + v 2) :=
    ((ArithFunction.var (1 : Fin 5)).add (ArithFunction.var 4)).eq
      ((ArithFunction.var 3).add (ArithFunction.var 2))
  have hval := (ArithFunction.seqAt hI0 (ArithFunction.const K) hcode hab).eq
    (ArithFunction.seqAt hI0 (ArithFunction.const K) hcode hcd)
  exact ((hab.lt hlen).imp ((hcd.lt hlen).imp (heq.imp hval))).all.all.all.all.congr
    (fun v ↦ by simp [CoherentNode, Fin.snoc])

theorem coherentNode_prefix {K p q : M} (hq : CoherentNode K q)
    (hpq : IsSeqPrefixM K p q) : CoherentNode K p := by
  intro a b c d hab hcd heq
  exact (hpq.2 _ hab).trans ((hq a b c d (hab.trans_le hpq.1) (hcd.trans_le hpq.1) heq).trans
    (hpq.2 _ hcd).symm)

def coherentTree (hACA : ModelsACA0 M S) (r K : M) : WordTree M S r K where
  nodes := {p | IsCodedSeqM r K p ∧ CoherentNode K p}
  coded := ((ArithDefinable.codedSeq hACA.1.1.1 (ArithFunction.const r)
    (ArithFunction.const K) (ArithFunction.var (0 : Fin 1))).and
    (coherentNode_arith hACA.1.1.1 K)).comprehension hACA
  valid := fun _ h ↦ h.1
  prefix_closed := fun _ _ hp hq hpq ↦ ⟨hp, coherentNode_prefix hq.2 hpq⟩

theorem coherentTree_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (w : CodedWord M S r) :
    (coherentTree hACA r K).HasPath w ↔ SignedCoherent w := by
  constructor
  · intro hw a b c d heq
    let N := mPair a b + mPair c d + 1
    obtain ⟨q, hq, _, hcoh⟩ := hw N
    have hab : mPair a b < N := lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
    have hcd : mPair c d < N := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
    have hpab : mPair a b < mUnpair1 (mPair N q) := by rwa [mUnpair1_mPair hACA.1.1.1]
    have hpcd : mPair c d < mUnpair1 (mPair N q) := by rwa [mUnpair1_mPair hACA.1.1.1]
    have h := hcoh a b c d hpab hpcd heq
    rw [mUnpair2_mPair hACA.1.1.1, hq.2 _ hab, hq.2 _ hcd] at h
    exact h
  · intro hw n
    obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr w n
    refine ⟨c, hc, hc.isCodedSeq hACA.1.1.1, fun a b d e hab hde heq ↦ ?_⟩
    rw [mUnpair1_mPair hACA.1.1.1] at hab hde
    rw [mUnpair2_mPair hACA.1.1.1, hc.2 _ hab, hc.2 _ hde]
    exact hw a b d e heq

end SignedWords

end BoundedHindman
