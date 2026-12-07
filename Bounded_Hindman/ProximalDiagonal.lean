import Bounded_Hindman.RegionalRelation

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace RegionalRelation

theorem rows_eq_of_proximal (hACA : ModelsACA0 M S) {r K : M}
    (U : WordTree M S r K)
    (hinv : U.ForwardInvariant hACA (ReindexAction.rowProduct hACA.1.1.1
      (SignedWords.positiveShift hACA.1.1.1) (SignedWords.positiveShift hACA.1.1.1)))
    (hret : U.UniformCylinderReturns hACA (ReindexAction.rowProduct hACA.1.1.1
      (SignedWords.positiveShift hACA.1.1.1) (SignedWords.positiveShift hACA.1.1.1)))
    {w : CodedWord M S r} (hw : U.HasPath w)
    (hprox : PositiveProximal hACA (w.row hACA 0) (w.row hACA 1)) :
    w.row hACA 0 = w.row hACA 1 := by
  let A := SignedWords.positiveShift hACA.1.1.1
  let D := ReindexAction.rowProduct hACA.1.1.1 A A
  apply CodedWord.ext
  intro j
  let L := rowBound 0 j + rowBound 1 j
  obtain ⟨c, hc, _⟩ := hw L
  have hnode : NodeAgrees K (mPair L c) w :=
    (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
  obtain ⟨R, _, hR⟩ := hret (mPair L c) (hc.isCodedSeq hACA.1.1.1) ⟨w, hw, hnode⟩
  let N := rowBound (j + 1 + R) (j + 1)
  obtain ⟨n, _, hn⟩ := hprox N 0
  obtain ⟨t, _, ht, hreturn⟩ := hR (D.act hACA n w) (hinv w hw n) 0
  have htR : t ≤ R := by simpa only [zero_add] using ht
  have hj0 : mPair 0 j < L := (mPair_lt_rowBound hACA.1.1.1 0 le_rfl).trans_le le_self_add
  have hj1 : mPair 1 j < L := (mPair_lt_rowBound hACA.1.1.1 1 le_rfl).trans_le le_add_self
  have hreturn' := (nodeAgrees_pair_iff hACA.1.1.1 (D.act hACA t (D.act hACA n w))).mp hreturn
  have h0 : (D.act hACA t (D.act hACA n w)).row hACA 0 j = w.row hACA 0 j :=
    (hreturn' _ hj0).symm.trans (hc.2 _ hj0)
  have h1 : (D.act hACA t (D.act hACA n w)).row hACA 1 j = w.row hACA 1 j :=
    (hreturn' _ hj1).symm.trans (hc.2 _ hj1)
  change ((ReindexAction.rowProduct hACA.1.1.1 A A).act hACA t
    ((ReindexAction.rowProduct hACA.1.1.1 A A).act hACA n w)).row hACA 0 j = _ at h0
  change ((ReindexAction.rowProduct hACA.1.1.1 A A).act hACA t
    ((ReindexAction.rowProduct hACA.1.1.1 A A).act hACA n w)).row hACA 1 j = _ at h1
  rw [ReindexAction.rowProduct_row_zero, ReindexAction.rowProduct_row_zero] at h0
  rw [ReindexAction.rowProduct_row_one, ReindexAction.rowProduct_row_one] at h1
  have hidx : A.idx t j < N := mPair_lt_rowBound_of_le hACA.1.1.1
    (add_le_add ((mUnpair1_le_self hACA.1.1.1 j).trans (le_of_lt (ExpArith.lt_add_one j))) htR)
    ((mUnpair2_le_self hACA.1.1.1 j).trans (le_of_lt (ExpArith.lt_add_one j)))
  exact h0.symm.trans ((hn _ hidx).trans h1)

theorem pair_tree_diagonal (hACA : ModelsACA0 M S) {r K : M}
    (U : WordTree M S r K)
    (hinv : U.ForwardInvariant hACA (ReindexAction.rowProduct hACA.1.1.1
      (SignedWords.positiveShift hACA.1.1.1) (SignedWords.positiveShift hACA.1.1.1)))
    (hret : U.UniformCylinderReturns hACA (ReindexAction.rowProduct hACA.1.1.1
      (SignedWords.positiveShift hACA.1.1.1) (SignedWords.positiveShift hACA.1.1.1)))
    (hprox : ∀ w, U.HasPath w → PositiveProximal hACA (w.row hACA 0) (w.row hACA 1)) :
    ∀ w, U.HasPath w → w.row hACA 0 = w.row hACA 1 :=
  fun w hw ↦ rows_eq_of_proximal hACA U hinv hret hw (hprox w hw)

end RegionalRelation

end BoundedHindman
