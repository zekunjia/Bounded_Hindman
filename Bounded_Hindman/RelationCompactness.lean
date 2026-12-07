import Bounded_Hindman.RegionalRelation
import Bounded_Hindman.ImageFamilies
import Bounded_Hindman.TreeChoice

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace CodedReindexMap

def MapPrefix (P : CodedReindexMap M S) (K p q : M) : Prop :=
  ∀ i < mUnpair1 p, P.idx i < mUnpair1 q ∧
    seqAt K (mUnpair2 p) i = seqAt K (mUnpair2 q) (P.idx i)

def TreePreimageNode (P : CodedReindexMap M S) {r K : M}
    (T R : WordTree M S r K) (q : M) : Prop :=
  q ∈ T.nodes ∧ ∀ p : M, IsCodedSeqM r K p → P.MapPrefix K p q → p ∈ R.nodes

theorem mapPrefix_arith (P : CodedReindexMap M S)
    (hI0 : ModelsISigma 0 M S) (K : M) :
    ArithDefinable S (fun v : Fin 2 → M ↦ P.MapPrefix K (v 0) (v 1)) := by
  have hi : ArithFunction S (fun v : Fin 3 → M ↦ P.idx (v 2)) :=
    P.idx_arith.reindex (fun _ ↦ 2)
  have hlp := ArithFunction.mUnpair1 hI0 (ArithFunction.var (0 : Fin 3))
  have hlq := ArithFunction.mUnpair1 hI0 (ArithFunction.var (1 : Fin 3))
  have hcp := ArithFunction.mUnpair2 hI0 (ArithFunction.var (0 : Fin 3))
  have hcq := ArithFunction.mUnpair2 hI0 (ArithFunction.var (1 : Fin 3))
  have heq := (ArithFunction.seqAt hI0 (.const K) hcp (.var 2)).eq
    (ArithFunction.seqAt hI0 (.const K) hcq hi)
  exact (((ArithFunction.var 2).lt hlp).imp ((hi.lt hlq).and heq)).all.congr
    (fun _ ↦ Iff.rfl)

theorem treePreimageNode_arith (P : CodedReindexMap M S)
    (hI0 : ModelsISigma 0 M S) {r K : M} (T R : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 1 → M ↦ P.TreePreimageNode T R (v 0)) := by
  have hp := ArithDefinable.codedSeq hI0 (.const r) (.const K) (ArithFunction.var (1 : Fin 2))
  have hmap := (P.mapPrefix_arith hI0 K).reindex ![(1 : Fin 2), 0]
  have hR := ArithDefinable.mem R.coded (1 : Fin 2)
  exact ((ArithDefinable.mem T.coded (0 : Fin 1)).and
    (hp.imp (hmap.imp hR)).all).congr (fun _ ↦ Iff.rfl)

theorem mapPrefix_trans (P : CodedReindexMap M S) {K p q q' : M}
    (hp : P.MapPrefix K p q) (hqq' : IsSeqPrefixM K q q') : P.MapPrefix K p q' := by
  intro i hi
  obtain ⟨hidx, heq⟩ := hp i hi
  exact ⟨hidx.trans_le hqq'.1, heq.trans (hqq'.2 _ hidx)⟩

noncomputable def treePreimage (P : CodedReindexMap M S)
    (hACA : ModelsACA0 M S) {r K : M} (T R : WordTree M S r K) :
    WordTree M S r K where
  nodes := {q | P.TreePreimageNode T R q}
  coded := (P.treePreimageNode_arith hACA.1.1.1 T R).comprehension hACA
  valid q hq := T.valid q hq.1
  prefix_closed q q' hq hq' hpre :=
    ⟨T.prefix_closed q q' hq hq'.1 hpre,
      fun p hp hmap ↦ hq'.2 p hp (P.mapPrefix_trans hmap hpre)⟩

theorem treePreimage_hasPath_iff (P : CodedReindexMap M S)
    (hACA : ModelsACA0 M S) {r K : M} (hr : r ≤ exp2 K)
    (T R : WordTree M S r K) (w : CodedWord M S r) :
    (P.treePreimage hACA T R).HasPath w ↔ T.HasPath w ∧ R.HasPath (P.act hACA w) := by
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨c, hc, hcT, _⟩ := hw n
      exact ⟨c, hc, hcT⟩
    · obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr (P.act hACA w) n
      obtain ⟨d, hd, _, hmap⟩ := hw (P.bound n)
      refine ⟨c, hc, hmap (mPair n c) (hc.isCodedSeq hACA.1.1.1) ?_⟩
      intro i hi
      rw [mUnpair1_mPair hACA.1.1.1] at hi
      rw [mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1,
        mUnpair2_mPair hACA.1.1.1]
      exact ⟨P.idx_lt_bound n i hi, (hc.2 i hi).trans (hd.2 _ (P.idx_lt_bound n i hi)).symm⟩
  · rintro ⟨hw, hPw⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, fun p hp hmap ↦ ?_⟩
    apply R.mem_of_hasPath hACA.1.1.1 hPw hp
    intro i hi
    have hm := hmap i hi
    rw [mUnpair1_mPair hACA.1.1.1] at hm
    rw [mUnpair2_mPair hACA.1.1.1] at hm
    exact hm.2.trans (hc.2 _ hm.1)

theorem treePreimage_mono (P : CodedReindexMap M S)
    (hACA : ModelsACA0 M S) {r K : M} {T T' R R' : WordTree M S r K}
    (hT : T.nodes ⊆ T'.nodes) (hR : R.nodes ⊆ R'.nodes) :
    (P.treePreimage hACA T R).nodes ⊆ (P.treePreimage hACA T' R').nodes :=
  fun _ h ↦ ⟨hT h.1, fun p hp hm ↦ hR (h.2 p hp hm)⟩

end CodedReindexMap

namespace CodedReindexFamily

noncomputable def actFamily (P : CodedReindexFamily M S)
    (hACA : ModelsACA0 M S) {r : M} (F : CodedWordFamily M S r) :
    CodedWordFamily M S r where
  word a := (P a).act hACA (F a)
  arith := F.eval_arith (.var 0) P.arith

theorem mapPrefix_arith (P : CodedReindexFamily M S)
    (hI0 : ModelsISigma 0 M S) (K : M) :
    ArithDefinable S (fun v : Fin 3 → M ↦ (P (v 0)).MapPrefix K (v 1) (v 2)) := by
  have hi : ArithFunction S (fun v : Fin 4 → M ↦ (P (v 0)).idx (v 3)) :=
    P.arith.reindex ![0, 3]
  have hlp := ArithFunction.mUnpair1 hI0 (ArithFunction.var (1 : Fin 4))
  have hlq := ArithFunction.mUnpair1 hI0 (ArithFunction.var (2 : Fin 4))
  have hcp := ArithFunction.mUnpair2 hI0 (ArithFunction.var (1 : Fin 4))
  have hcq := ArithFunction.mUnpair2 hI0 (ArithFunction.var (2 : Fin 4))
  have heq := (ArithFunction.seqAt hI0 (.const K) hcp (.var 3)).eq
    (ArithFunction.seqAt hI0 (.const K) hcq hi)
  exact (((ArithFunction.var 3).lt hlp).imp ((hi.lt hlq).and heq)).all.congr
    (fun _ ↦ Iff.rfl)

theorem treePreimageNode_arith (P : CodedReindexFamily M S)
    (hI0 : ModelsISigma 0 M S) {r K : M} (F G : WordTreeFamily M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦
      (P (v 0)).TreePreimageNode (F (v 0)) (G (v 0)) (v 1)) := by
  have hp := ArithDefinable.codedSeq hI0 (.const r) (.const K) (ArithFunction.var (2 : Fin 3))
  have hmap := (P.mapPrefix_arith hI0 K).reindex ![(0 : Fin 3), 2, 1]
  have hG := G.member_definable hI0 (ArithFunction.var (0 : Fin 3)) (.var 2)
  exact ((F.member_definable hI0 (ArithFunction.var (0 : Fin 2)) (.var 1)).and
    (hp.imp (hmap.imp hG)).all).congr (fun _ ↦ Iff.rfl)

noncomputable def treePreimageFamily (P : CodedReindexFamily M S)
    (hACA : ModelsACA0 M S) {r K : M} (F G : WordTreeFamily M S r K) :
    WordTreeFamily M S r K where
  tree a := (P a).treePreimage hACA (F a) (G a)
  coded := by
    have ha := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hq := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    exact ((P.treePreimageNode_arith hACA.1.1.1 F G).comp
      ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0)), (fun v : Fin 1 → M ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact ha; exact hq)).comprehension hACA

end CodedReindexFamily

namespace WordTreeFamily

theorem unbounded_definable (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : WordTreeFamily M S r K) :
    ArithDefinable S (fun v : Fin 1 → M ↦ (F (v 0)).UnboundedLengths) := by
  have hmem := F.member_definable hI0 (ArithFunction.var (0 : Fin 3)) (.var 2)
  have hlen := (ArithFunction.var (1 : Fin 3)).le
    (ArithFunction.mUnpair1 hI0 (ArithFunction.var 2))
  exact (hmem.and hlen).ex.all.congr (fun _ ↦ Iff.rfl)

end WordTreeFamily

namespace CodedWordFamily

theorem hasPath_of_cofinalTail {r K : M} (F : CodedWordFamily M S r)
    (T : WordTree M S r K) {w : CodedWord M S r} (hw : F.CofinalLimit w)
    (B : M) (hF : ∀ a : M, B < a → T.HasPath (F a)) : T.HasPath w := by
  intro n
  obtain ⟨a, ha, hagree⟩ := hw n B
  obtain ⟨c, hc, hcT⟩ := hF a ha n
  exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hagree i hi)⟩, hcT⟩

theorem CofinalLimit.pair_left (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    {F G : CodedWordFamily M S r} {z : CodedWord M S r}
    (hz : (F.pair hACA hr G).CofinalLimit z) : F.CofinalLimit (z.row hACA 0) := by
  intro n B
  obtain ⟨a, ha, hagree⟩ := hz (rowBound 0 n) B
  refine ⟨a, ha, ?_⟩
  simpa only [CodedWordFamily.pair, CodedWord.row_pair_zero] using
    CodedWord.row_agree hACA 0 hagree

theorem CofinalLimit.pair_right (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    {F G : CodedWordFamily M S r} {z : CodedWord M S r}
    (hz : (F.pair hACA hr G).CofinalLimit z) : G.CofinalLimit (z.row hACA 1) := by
  intro n B
  obtain ⟨a, ha, hagree⟩ := hz (rowBound 1 n) B
  refine ⟨a, ha, ?_⟩
  simpa only [CodedWordFamily.pair, CodedWord.row_pair_one] using
    CodedWord.row_agree hACA 1 hagree

end CodedWordFamily

namespace WordTree

def pairWindow (s : M) : M := rowBound 0 s + rowBound 1 s

theorem pairWindow_zero_bound (hI0 : ModelsISigma 0 M S) {s i : M} (hi : i < s) :
    mPair 0 i < pairWindow s :=
  (mPair_lt_rowBound hI0 0 hi.le).trans_le le_self_add

theorem pairWindow_one_bound (hI0 : ModelsISigma 0 M S) {s i : M} (hi : i < s) :
    mPair 1 i < pairWindow s :=
  (mPair_lt_rowBound hI0 1 hi.le).trans_le le_add_self

theorem agree_two_rows (hACA : ModelsACA0 M S) {r s : M}
    {w v : CodedWord M S r} (h : WordAgree w v (pairWindow s)) :
    WordAgree (w.row hACA 0) (v.row hACA 0) s ∧
      WordAgree (w.row hACA 1) (v.row hACA 1) s :=
  ⟨fun i hi ↦ h (mPair 0 i) (pairWindow_zero_bound hACA.1.1.1 hi),
    fun i hi ↦ h (mPair 1 i) (pairWindow_one_bound hACA.1.1.1 hi)⟩

theorem pairNearNode_of_pairNear (hACA : ModelsACA0 M S) {r K s q : M}
    (R : WordTree M S r K) {w : CodedWord M S r}
    (hq : NodeAgrees K q w) (hnear : R.PairNear hACA s w) : R.PairNearNode s q := by
  obtain ⟨z, hz, h0, h1⟩ := hnear
  obtain ⟨c, hc, _⟩ := hz (pairWindow s)
  have hzc : NodeAgrees K (mPair (pairWindow s) c) z :=
    (nodeAgrees_pair_iff hACA.1.1.1 z).mpr hc.2
  refine ⟨mPair (pairWindow s) c,
    R.live_of_path hACA (hc.isCodedSeq hACA.1.1.1) hz hzc, fun i hi ↦ ?_⟩
  rw [mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
  exact ⟨⟨pairWindow_zero_bound hACA.1.1.1 hi, pairWindow_one_bound hACA.1.1.1 hi⟩,
    fun hqi ↦ (hc.2 _ (pairWindow_zero_bound hACA.1.1.1 hi)).trans
      ((h0 i hi).trans (hq _ hqi).symm),
    fun hqi ↦ (hc.2 _ (pairWindow_one_bound hACA.1.1.1 hi)).trans
      ((h1 i hi).trans (hq _ hqi).symm)⟩

theorem pairNear_of_pairNearNode (hACA : ModelsACA0 M S) {r K s q : M}
    (R : WordTree M S r K) {w : CodedWord M S r}
    (hq : NodeAgrees K q w) (hlen : pairWindow s ≤ mUnpair1 q)
    (hnear : R.PairNearNode s q) : R.PairNear hACA s w := by
  obtain ⟨p, hp, hmatch⟩ := hnear
  obtain ⟨z, hz, hzp⟩ := R.exists_path_of_live hACA hp
  refine ⟨z, hz, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hmatch i hi
    have hq0 := (pairWindow_zero_bound hACA.1.1.1 hi).trans_le hlen
    exact (hzp _ h.1.1).symm.trans ((h.2.1 hq0).trans (hq _ hq0))
  · have h := hmatch i hi
    have hq1 := (pairWindow_one_bound hACA.1.1.1 hi).trans_le hlen
    exact (hzp _ h.1.2).symm.trans ((h.2.2 hq1).trans (hq _ hq1))

def OutsidePairNode {r K : M} (R : WordTree M S r K) (s q : M) : Prop :=
  ∀ p : M, IsCodedSeqM r K p → mUnpair1 p = pairWindow s →
    R.PairNearNode s p → ¬ IsSeqPrefixM K p q

theorem outsidePairNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (R : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ R.OutsidePairNode (v 0) (v 1)) := by
  have hvalid := ArithDefinable.codedSeq hI0 (.const r) (.const K) (ArithFunction.var (2 : Fin 3))
  have hwindow : ArithFunction S (fun v : Fin 3 → M ↦ pairWindow (v 0)) :=
    (ArithFunction.rowBound (.const 0) (.var 0)).add
      (ArithFunction.rowBound (.const 1) (.var 0))
  have hlen := (ArithFunction.mUnpair1 hI0 (ArithFunction.var (2 : Fin 3))).eq hwindow
  have hnear := (R.pairNearNode_arith hI0).reindex ![(0 : Fin 3), 2]
  have hprefix := ArithDefinable.seqPrefix hI0 (.const K)
    (ArithFunction.var (2 : Fin 3)) (.var 1)
  exact (hvalid.imp (hlen.imp (hnear.imp hprefix.not))).all.congr (fun _ ↦ Iff.rfl)

theorem outsidePairNode_prefix {r K s q q' : M} (R : WordTree M S r K)
    (hq' : R.OutsidePairNode s q') (hpre : IsSeqPrefixM K q q') : R.OutsidePairNode s q :=
  fun _ hp hlen hnear hpq ↦ hq' _ hp hlen hnear (seqPrefix_trans hpq hpre)

noncomputable def outsidePairNeighborhood (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (s : M) : WordTree M S r K where
  nodes := {q | q ∈ (T.product hACA T).nodes ∧ R.OutsidePairNode s q}
  coded := by
    have h := (R.outsidePairNode_arith hACA.1.1.1).comp
      ![(fun _ : Fin 1 → M ↦ s), (fun v : Fin 1 → M ↦ v 0)]
      (fun i ↦ by fin_cases i; exact .const s; exact .var 0)
    exact ((ArithDefinable.mem (T.product hACA T).coded (0 : Fin 1)).and h).comprehension hACA
  valid q hq := (T.product hACA T).valid q hq.1
  prefix_closed q q' hq hq' hpre :=
    ⟨(T.product hACA T).prefix_closed q q' hq hq'.1 hpre,
      R.outsidePairNode_prefix hq'.2 hpre⟩

theorem outsidePairNeighborhood_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (s : M) (w : CodedWord M S r) :
    (T.outsidePairNeighborhood hACA R s).HasPath w ↔
      (T.product hACA T).HasPath w ∧ ¬ R.PairNear hACA s w := by
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, fun hnear ↦ ?_⟩
    · obtain ⟨c, hc, hprod, _⟩ := hw n
      exact ⟨c, hc, hprod⟩
    · obtain ⟨c, hc, _, hout⟩ := hw (pairWindow s)
      exact hout (mPair (pairWindow s) c) (hc.isCodedSeq hACA.1.1.1)
        (mUnpair1_mPair hACA.1.1.1 _ _)
        (R.pairNearNode_of_pairNear hACA
          ((nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2) hnear)
        (seqPrefix_refl _ _)
  · rintro ⟨hw, hout⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, fun p hp hlen hnear hprefix ↦ ?_⟩
    apply hout
    apply R.pairNear_of_pairNearNode hACA (q := p) ?_ hlen.ge hnear
    intro i hi
    have hn := hi.trans_le hprefix.1
    rw [mUnpair1_mPair hACA.1.1.1] at hn
    have hval := hprefix.2 i hi
    rw [mUnpair2_mPair hACA.1.1.1] at hval
    exact hval.trans (hc.2 i hn)

noncomputable def outsidePairNeighborhoodFamily (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) : WordTreeFamily M S r K where
  tree s := T.outsidePairNeighborhood hACA R s
  coded := by
    have hs := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hq := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have h := (R.outsidePairNode_arith hACA.1.1.1).comp
      ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0)), (fun v : Fin 1 → M ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact hs; exact hq)
    exact ((hq.mem (T.product hACA T).coded).and h).comprehension hACA

end WordTree

end BoundedHindman
