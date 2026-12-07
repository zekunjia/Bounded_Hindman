import Bounded_Hindman.CodedProducts

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace WordTree

def Relation (hACA : ModelsACA0 M S) {r K : M} (hr0 : 0 < r)
    (R : WordTree M S r K) (x y : CodedWord M S r) : Prop :=
  R.HasPath (CodedWord.pair hACA hr0 x y)

def PairNear (hACA : ModelsACA0 M S) {r K : M}
    (R : WordTree M S r K) (s : M) (w : CodedWord M S r) : Prop :=
  ∃ z : CodedWord M S r, R.HasPath z ∧
    WordAgree (z.row hACA 0) (w.row hACA 0) s ∧
    WordAgree (z.row hACA 1) (w.row hACA 1) s

def PairNearNode {r K : M} (R : WordTree M S r K) (s q : M) : Prop :=
  ∃ p : M, R.Live p ∧ ∀ i < s,
    (mPair 0 i < mUnpair1 p ∧ mPair 1 i < mUnpair1 p) ∧
    (mPair 0 i < mUnpair1 q →
      seqAt K (mUnpair2 p) (mPair 0 i) = seqAt K (mUnpair2 q) (mPair 0 i)) ∧
    (mPair 1 i < mUnpair1 q →
      seqAt K (mUnpair2 p) (mPair 1 i) = seqAt K (mUnpair2 q) (mPair 1 i))

theorem pairNearNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (R : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ R.PairNearNode (v 0) (v 1)) := by
  have hzero : ArithFunction S (fun v : Fin 4 → M ↦ mPair 0 (v 3)) :=
    ArithFunction.mPair hI0 (.const 0) (.var 3)
  have hone : ArithFunction S (fun v : Fin 4 → M ↦ mPair 1 (v 3)) :=
    ArithFunction.mPair hI0 (.const 1) (.var 3)
  have hplen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 2)) :=
    ArithFunction.mUnpair1 hI0 (.var 2)
  have hqlen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (.var 1)
  have hpcode : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair2 (v 2)) :=
    ArithFunction.mUnpair2 hI0 (.var 2)
  have hqcode : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (.var 1)
  have heq0 := (ArithFunction.seqAt hI0 (.const K) hpcode hzero).eq
    (ArithFunction.seqAt hI0 (.const K) hqcode hzero)
  have heq1 := (ArithFunction.seqAt hI0 (.const K) hpcode hone).eq
    (ArithFunction.seqAt hI0 (.const K) hqcode hone)
  have hbody := ((hzero.lt hplen).and (hone.lt hplen)).and
    (((hzero.lt hqlen).imp heq0).and ((hone.lt hqlen).imp heq1))
  have hall := (((ArithFunction.var (3 : Fin 4)).lt (.var 0)).imp hbody).all
  have hlive : ArithDefinable S (fun v : Fin 3 → M ↦ R.Live (v 2)) :=
    R.live_definable hI0 (.var 2)
  exact (hlive.and hall).ex.congr (fun _ ↦ Iff.rfl)

theorem pairNearNode_prefix {r K s p q : M} (R : WordTree M S r K)
    (hq : R.PairNearNode s q) (hpq : IsSeqPrefixM K p q) : R.PairNearNode s p := by
  obtain ⟨z, hz, hmatch⟩ := hq
  refine ⟨z, hz, fun i hi ↦ ?_⟩
  have h := hmatch i hi
  exact ⟨h.1, fun hiq ↦ (h.2.1 (hiq.trans_le hpq.1)).trans (hpq.2 _ hiq).symm,
    fun hiq ↦ (h.2.2 (hiq.trans_le hpq.1)).trans (hpq.2 _ hiq).symm⟩

theorem pairNearNode_mono {r K s t q : M} (R : WordTree M S r K)
    (hst : s ≤ t) (hq : R.PairNearNode t q) : R.PairNearNode s q := by
  obtain ⟨p, hp, hm⟩ := hq
  exact ⟨p, hp, fun i hi ↦ hm i (hi.trans_le hst)⟩

noncomputable def pairNeighborhood (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (s : M) : WordTree M S r K where
  nodes := {q | q ∈ (T.product hACA T).nodes ∧ R.PairNearNode s q}
  coded := by
    have hnear := (R.pairNearNode_arith hACA.1.1.1).comp
      ![(fun _ : Fin 1 → M ↦ s), (fun v : Fin 1 → M ↦ v 0)]
      (fun i ↦ by fin_cases i; exact .const s; exact .var 0)
    exact ((ArithDefinable.mem (T.product hACA T).coded (0 : Fin 1)).and hnear).comprehension hACA
  valid q hq := (T.product hACA T).valid q hq.1
  prefix_closed p q hp hq hpq :=
    ⟨(T.product hACA T).prefix_closed p q hp hq.1 hpq, R.pairNearNode_prefix hq.2 hpq⟩

theorem pairNeighborhood_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (s : M) (w : CodedWord M S r) :
    (T.pairNeighborhood hACA R s).HasPath w ↔
      (T.product hACA T).HasPath w ∧ R.PairNear hACA s w := by
  let L : M := rowBound 0 s + rowBound 1 s
  have hbound0 (i : M) (hi : i < s) : mPair 0 i < L :=
    (mPair_lt_rowBound hACA.1.1.1 0 hi.le).trans_le le_self_add
  have hbound1 (i : M) (hi : i < s) : mPair 1 i < L :=
    (mPair_lt_rowBound hACA.1.1.1 1 hi.le).trans_le le_add_self
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, ?_⟩
    · obtain ⟨c, hc, hmem⟩ := hw n
      exact ⟨c, hc, hmem.1⟩
    · obtain ⟨c, hc, hmem⟩ := hw L
      obtain ⟨p, hp, hmatch⟩ := hmem.2
      obtain ⟨z, hz, hzp⟩ := R.exists_path_of_live hACA hp
      refine ⟨z, hz, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have h := hmatch i hi
        have hq := h.2.1 (by rw [mUnpair1_mPair hACA.1.1.1]; exact hbound0 i hi)
        rw [mUnpair2_mPair hACA.1.1.1] at hq
        exact (hzp (mPair 0 i) h.1.1).symm.trans (hq.trans (hc.2 _ (hbound0 i hi)))
      · have h := hmatch i hi
        have hq := h.2.2 (by rw [mUnpair1_mPair hACA.1.1.1]; exact hbound1 i hi)
        rw [mUnpair2_mPair hACA.1.1.1] at hq
        exact (hzp (mPair 1 i) h.1.2).symm.trans (hq.trans (hc.2 _ (hbound1 i hi)))
  · rintro ⟨hw, z, hz, hagree0, hagree1⟩ n
    obtain ⟨c, hc, hprod⟩ := hw n
    obtain ⟨d, hd, _⟩ := hz L
    have hzp : NodeAgrees K (mPair L d) z := (nodeAgrees_pair_iff hACA.1.1.1 z).mpr hd.2
    refine ⟨c, hc, hprod, mPair L d,
      R.live_of_path hACA (hd.isCodedSeq hACA.1.1.1) hz hzp, fun i hi ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mUnpair1_mPair hACA.1.1.1]
      exact ⟨hbound0 i hi, hbound1 i hi⟩
    · intro hq
      rw [mUnpair1_mPair hACA.1.1.1] at hq
      rw [mUnpair2_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
      exact (hd.2 _ (hbound0 i hi)).trans ((hagree0 i hi).trans (hc.2 _ hq).symm)
    · intro hq
      rw [mUnpair1_mPair hACA.1.1.1] at hq
      rw [mUnpair2_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
      exact (hd.2 _ (hbound1 i hi)).trans ((hagree1 i hi).trans (hc.2 _ hq).symm)

noncomputable def pairNeighborhoodFamily (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) : WordTreeFamily M S r K where
  tree s := T.pairNeighborhood hACA R s
  coded := by
    have hs := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hq := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hnear := (R.pairNearNode_arith hACA.1.1.1).comp
      ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0)), (fun v : Fin 1 → M ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact hs; exact hq)
    exact ((hq.mem (T.product hACA T).coded).and hnear).comprehension hACA

theorem pairNeighborhoodFamily_decreasing (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) : (T.pairNeighborhoodFamily hACA R).Decreasing := by
  intro s t hst q hq
  exact ⟨hq.1, R.pairNearNode_mono hst hq.2⟩

theorem pairNear_self (hACA : ModelsACA0 M S) {r K s : M}
    (R : WordTree M S r K) {w : CodedWord M S r} (hw : R.HasPath w) : R.PairNear hACA s w :=
  ⟨w, hw, WordAgree.refl _ _, WordAgree.refl _ _⟩

theorem pairNear_mono (hACA : ModelsACA0 M S) {r K s t : M}
    (R : WordTree M S r K) {w : CodedWord M S r} (hst : s ≤ t)
    (hw : R.PairNear hACA t w) : R.PairNear hACA s w := by
  obtain ⟨z, hz, h0, h1⟩ := hw
  exact ⟨z, hz, h0.mono hst, h1.mono hst⟩

theorem forall_pairNear_iff_hasPath (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (R : WordTree M S r K)
    (hRpad : ∀ z : CodedWord M S r, R.HasPath z → z.PairPadded)
    (w : CodedWord M S r) (hwpad : w.PairPadded) :
    (∀ s : M, R.PairNear hACA s w) ↔ R.HasPath w := by
  constructor
  · intro h n
    obtain ⟨z, hz, h0, h1⟩ := h n
    have hagree := CodedWord.pair_agree hACA hr0 h0 h1
    rw [CodedWord.pair_rows hACA hr0 z (hRpad z hz),
      CodedWord.pair_rows hACA hr0 w hwpad] at hagree
    obtain ⟨c, hc, hcR⟩ := hz n
    exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hagree i hi)⟩, hcR⟩
  · intro h _
    exact R.pairNear_self hACA h

theorem pairNeighborhood_intersection (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T R : WordTree M S r K)
    (hRpad : ∀ z : CodedWord M S r, R.HasPath z → z.PairPadded)
    (w : CodedWord M S r) :
    (∀ s : M, (T.pairNeighborhood hACA R s).HasPath w) ↔
      (T.product hACA T).HasPath w ∧ R.HasPath w := by
  constructor
  · intro h
    have hw := ((T.pairNeighborhood_hasPath_iff hACA R 0 w).mp (h 0)).1
    have hp := ((T.product_hasPath_iff hACA hr T w).mp hw).1
    exact ⟨hw, (R.forall_pairNear_iff_hasPath hACA hr0 hRpad w hp).mp
      (fun s ↦ ((T.pairNeighborhood_hasPath_iff hACA R s w).mp (h s)).2)⟩
  · rintro ⟨hw, hR⟩ s
    exact (T.pairNeighborhood_hasPath_iff hACA R s w).mpr ⟨hw, R.pairNear_self hACA hR⟩

end WordTree

end BoundedHindman
