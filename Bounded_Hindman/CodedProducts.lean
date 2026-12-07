import Bounded_Hindman.CodedImages
import Bounded_Hindman.CofinalTrees

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def rowBound (a L : M) : M := (a + L) * (a + L + 1) + L + 1

theorem mPair_lt_rowBound (hI0 : ModelsISigma 0 M S) (a : M) {i L : M}
    (hi : i ≤ L) : mPair a i < rowBound a L := by
  have hmul : (a + i) * (a + i + 1) ≤ (a + L) * (a + L + 1) :=
    mul_le_mul (add_le_add le_rfl hi) (add_le_add (add_le_add le_rfl hi) le_rfl)
      zero_le zero_le
  calc
    mPair a i = divM ((a + i) * (a + i + 1)) 2 + i := rfl
    _ ≤ (a + i) * (a + i + 1) + i := add_le_add (divM_le hI0 ExpArith.two_pos) le_rfl
    _ ≤ (a + L) * (a + L + 1) + L := add_le_add hmul hi
    _ < rowBound a L := ExpArith.lt_add_one _

theorem mUnpair1_le_self (hI0 : ModelsISigma 0 M S) (p : M) : mUnpair1 p ≤ p :=
  (le_mPair_left hI0 _ _).trans_eq (mPair_mUnpair hI0 p)

theorem mUnpair2_le_self (hI0 : ModelsISigma 0 M S) (p : M) : mUnpair2 p ≤ p :=
  (le_mPair_right hI0 _ _).trans_eq (mPair_mUnpair hI0 p)

theorem mPair_lt_rowBound_of_le (hI0 : ModelsISigma 0 M S) {a b A B : M}
    (ha : a ≤ A) (hb : b ≤ B) : mPair a b < rowBound A B := by
  have hab := add_le_add ha hb
  have hmul : (a + b) * (a + b + 1) ≤ (A + B) * (A + B + 1) :=
    mul_le_mul hab (add_le_add hab le_rfl) zero_le zero_le
  calc
    mPair a b = divM ((a + b) * (a + b + 1)) 2 + b := rfl
    _ ≤ (a + b) * (a + b + 1) + b := add_le_add (divM_le hI0 ExpArith.two_pos) le_rfl
    _ ≤ (A + B) * (A + B + 1) + B := add_le_add hmul hb
    _ < rowBound A B := ExpArith.lt_add_one _

theorem ArithFunction.rowBound {n : ℕ} {a L : (Fin n → M) → M}
    (ha : ArithFunction S a) (hL : ArithFunction S L) :
    ArithFunction S (fun v ↦ rowBound (a v) (L v)) :=
  (((ha.add hL).mul ((ha.add hL).add (.const 1))).add hL).add (.const 1)

namespace CodedReindexMap

noncomputable def row (hI0 : ModelsISigma 0 M S) (a : M) : CodedReindexMap M S where
  idx i := mPair a i
  idx_arith := ArithFunction.mPair hI0 (.const a) (.var 0)
  bound L := rowBound a L
  bound_arith := ArithFunction.rowBound (.const a) (.var 0)
  idx_lt_bound _ _ hi := mPair_lt_rowBound hI0 a hi.le

end CodedReindexMap

namespace CodedWord

noncomputable def row (hACA : ModelsACA0 M S) {r : M} (a : M)
    (w : CodedWord M S r) : CodedWord M S r :=
  (CodedReindexMap.row hACA.1.1.1 a).act hACA w

@[simp] theorem row_apply (hACA : ModelsACA0 M S) {r : M} (a : M)
    (w : CodedWord M S r) (i : M) : row hACA a w i = w (mPair a i) := rfl

noncomputable def pair (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) : CodedWord M S r where
  val p := if mUnpair1 p = 0 then w (mUnpair2 p)
    else if mUnpair1 p = 1 then v (mUnpair2 p) else 0
  coded := by
    classical
    have hf := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hs := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hw := (ArithFunction.of_isCodedFun hACA.1.1.1 w.coded).comp
      (fun _ ↦ fun x : Fin 1 → M ↦ mUnpair2 (x 0)) (fun _ ↦ hs)
    have hv := (ArithFunction.of_isCodedFun hACA.1.1.1 v.coded).comp
      (fun _ ↦ fun x : Fin 1 → M ↦ mUnpair2 (x 0)) (fun _ ↦ hs)
    exact (ArithFunction.ite (hf.eq (.const 0)) hw
      (ArithFunction.ite (hf.eq (.const 1)) hv (.const 0))).isCodedFun hACA
  bound p := by split_ifs <;> first | exact w.bound _ | exact v.bound _ | exact hr

@[simp] theorem pair_apply (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) (p : M) :
    pair hACA hr w v p = if mUnpair1 p = 0 then w (mUnpair2 p)
      else if mUnpair1 p = 1 then v (mUnpair2 p) else 0 := rfl

@[simp] theorem pair_zero (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) (i : M) : pair hACA hr w v (mPair 0 i) = w i := by
  simp only [pair_apply, mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1, ite_true]

@[simp] theorem pair_one (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) (i : M) : pair hACA hr w v (mPair 1 i) = v i := by
  simp only [pair_apply, mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1,
    one_ne_zero, ite_false, ite_true]

@[simp] theorem row_pair_zero (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) : row hACA 0 (pair hACA hr w v) = w :=
  CodedWord.ext (pair_zero hACA hr w v)

@[simp] theorem row_pair_one (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) : row hACA 1 (pair hACA hr w v) = v :=
  CodedWord.ext (pair_one hACA hr w v)

def PairPadded {r : M} (w : CodedWord M S r) : Prop :=
  ∀ p : M, mUnpair1 p ≠ 0 → mUnpair1 p ≠ 1 → w p = 0

theorem pair_padded (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v : CodedWord M S r) : (pair hACA hr w v).PairPadded := by
  intro p hp0 hp1
  simp only [pair_apply, ite_eq_right hp0, ite_eq_right hp1]

theorem pair_rows (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w : CodedWord M S r) (hw : w.PairPadded) :
    pair hACA hr (row hACA 0 w) (row hACA 1 w) = w := by
  apply CodedWord.ext
  intro p
  by_cases hp0 : mUnpair1 p = 0
  · simp only [pair_apply, ite_eq_left hp0, row_apply]
    rw [← hp0, mPair_mUnpair hACA.1.1.1]
  · by_cases hp1 : mUnpair1 p = 1
    · simp only [pair_apply, ite_eq_right hp0, ite_eq_left hp1, row_apply]
      rw [← hp1, mPair_mUnpair hACA.1.1.1]
    · simp only [pair_apply, ite_eq_right hp0, ite_eq_right hp1]
      exact (hw p hp0 hp1).symm

theorem pair_injective (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    {w v w' v' : CodedWord M S r}
    (h : pair hACA hr w v = pair hACA hr w' v') : w = w' ∧ v = v' := by
  constructor
  · simpa only [row_pair_zero] using congrArg (row hACA 0) h
  · simpa only [row_pair_one] using congrArg (row hACA 1) h

noncomputable def triple (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v z : CodedWord M S r) : CodedWord M S r :=
  pair hACA hr (pair hACA hr w v) z

@[simp] theorem triple_first (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v z : CodedWord M S r) : row hACA 0 (row hACA 0 (triple hACA hr w v z)) = w := by
  simp only [triple, row_pair_zero]

@[simp] theorem triple_second (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v z : CodedWord M S r) : row hACA 1 (row hACA 0 (triple hACA hr w v z)) = v := by
  simp only [triple, row_pair_zero, row_pair_one]

@[simp] theorem triple_third (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v z : CodedWord M S r) : row hACA 1 (triple hACA hr w v z) = z := by
  simp only [triple, row_pair_one]

theorem row_agree (hACA : ModelsACA0 M S) {r L : M} (a : M)
    {w v : CodedWord M S r} (h : WordAgree w v (rowBound a L)) :
    WordAgree (row hACA a w) (row hACA a v) L :=
  (CodedReindexMap.row hACA.1.1.1 a).act_agree hACA h

theorem pair_agree (hACA : ModelsACA0 M S) {r L : M} (hr : 0 < r)
    {w v w' v' : CodedWord M S r} (hw : WordAgree w w' L) (hv : WordAgree v v' L) :
    WordAgree (pair hACA hr w v) (pair hACA hr w' v') L := by
  intro p hp
  have hcol : mUnpair2 p < L := (mUnpair2_le_self hACA.1.1.1 p).trans_lt hp
  by_cases h0 : mUnpair1 p = 0
  · simpa only [pair_apply, ite_eq_left h0] using hw (mUnpair2 p) hcol
  · by_cases h1 : mUnpair1 p = 1
    · simpa only [pair_apply, ite_eq_right h0, ite_eq_left h1] using hv (mUnpair2 p) hcol
    · simp only [pair_apply, ite_eq_right h0, ite_eq_right h1]

end CodedWord

namespace CodedWordFamily

noncomputable def pair (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (F G : CodedWordFamily M S r) : CodedWordFamily M S r where
  word a := CodedWord.pair hACA hr (F a) (G a)
  arith := by
    classical
    have hf := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (1 : Fin 2))
    have hs := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (1 : Fin 2))
    exact ArithFunction.ite (hf.eq (.const 0)) (F.eval_arith (.var 0) hs)
      (ArithFunction.ite (hf.eq (.const 1)) (G.eval_arith (.var 0) hs) (.const 0))

noncomputable def row (hACA : ModelsACA0 M S) {r : M} (a : M)
    (F : CodedWordFamily M S r) : CodedWordFamily M S r where
  word n := CodedWord.row hACA a (F n)
  arith := F.eval_arith (.var 0) (ArithFunction.mPair hACA.1.1.1 (.const a) (.var 1))

end CodedWordFamily

namespace WordTree

def RowCondition {r K : M} (T : WordTree M S r K) (a q : M) : Prop :=
  ∀ p : M, IsCodedSeqM r K p →
    (∀ i < mUnpair1 p, mPair a i < mUnpair1 q) →
    (∀ i < mUnpair1 p, seqAt K (mUnpair2 p) i = seqAt K (mUnpair2 q) (mPair a i)) →
    p ∈ T.nodes

def PairPaddingNode (K q : M) : Prop :=
  ∀ i < mUnpair1 q, mUnpair1 i ≠ 0 → mUnpair1 i ≠ 1 → seqAt K (mUnpair2 q) i = 0

def ProductNode {r K : M} (T U : WordTree M S r K) (q : M) : Prop :=
  IsCodedSeqM r K q ∧ PairPaddingNode K q ∧ T.RowCondition 0 q ∧ U.RowCondition 1 q

theorem rowCondition_prefix {r K a p q : M} (T : WordTree M S r K)
    (hq : T.RowCondition a q) (hpq : IsSeqPrefixM K p q) : T.RowCondition a p := by
  intro z hz hvisible hmatch
  exact hq z hz (fun i hi ↦ (hvisible i hi).trans_le hpq.1)
    (fun i hi ↦ (hmatch i hi).trans (hpq.2 (mPair a i) (hvisible i hi)))

theorem pairPaddingNode_prefix {K p q : M} (hq : PairPaddingNode K q)
    (hpq : IsSeqPrefixM K p q) : PairPaddingNode K p := by
  intro i hi h0 h1
  exact (hpq.2 i hi).trans (hq i (hi.trans_le hpq.1) h0 h1)

theorem rowCondition_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (a : M) :
    ArithDefinable S (fun v : Fin 1 → M ↦ T.RowCondition a (v 0)) := by
  have hq : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 0)) :=
    ArithFunction.mUnpair1 hI0 (.var 0)
  have hp : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (.var 1)
  have hidx : ArithFunction S (fun v : Fin 3 → M ↦ mPair a (v 2)) :=
    ArithFunction.mPair hI0 (.const a) (.var 2)
  have hvisible := (((ArithFunction.var 2).lt hp).imp (hidx.lt hq)).all
  have hleft : ArithFunction S (fun v : Fin 3 → M ↦ seqAt K (mUnpair2 (v 1)) (v 2)) :=
    ArithFunction.seqAt hI0 (.const K) (ArithFunction.mUnpair2 hI0 (.var 1)) (.var 2)
  have hright : ArithFunction S (fun v : Fin 3 → M ↦
      seqAt K (mUnpair2 (v 0)) (mPair a (v 2))) :=
    ArithFunction.seqAt hI0 (.const K) (ArithFunction.mUnpair2 hI0 (.var 0)) hidx
  have hmatch := (((ArithFunction.var 2).lt hp).imp (hleft.eq hright)).all
  have hvalid : ArithDefinable S (fun v : Fin 2 → M ↦ IsCodedSeqM r K (v 1)) :=
    ArithDefinable.codedSeq hI0 (.const r) (.const K) (.var 1)
  exact (hvalid.imp (hvisible.imp (hmatch.imp (ArithDefinable.mem T.coded 1)))).all.congr
    (fun _ ↦ Iff.rfl)

theorem pairPaddingNode_arith (hI0 : ModelsISigma 0 M S) (K : M) :
    ArithDefinable S (fun v : Fin 1 → M ↦ PairPaddingNode K (v 0)) := by
  have hrow : ArithFunction S (fun v : Fin 2 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (.var 1)
  have hlen : ArithFunction S (fun v : Fin 2 → M ↦ mUnpair1 (v 0)) :=
    ArithFunction.mUnpair1 hI0 (.var 0)
  have hvalue : ArithFunction S (fun v : Fin 2 → M ↦ seqAt K (mUnpair2 (v 0)) (v 1)) :=
    ArithFunction.seqAt hI0 (.const K) (ArithFunction.mUnpair2 hI0 (.var 0)) (.var 1)
  exact (((ArithFunction.var 1).lt hlen).imp
    ((hrow.eq (.const 0)).not.imp ((hrow.eq (.const 1)).not.imp
      (hvalue.eq (.const 0))))).all.congr (fun _ ↦ Iff.rfl)

noncomputable def product (hACA : ModelsACA0 M S) {r K : M}
    (T U : WordTree M S r K) : WordTree M S r K where
  nodes := {q | ProductNode T U q}
  coded := by
    have hvalid : ArithDefinable S (fun v : Fin 1 → M ↦ IsCodedSeqM r K (v 0)) :=
      ArithDefinable.codedSeq hACA.1.1.1 (.const r) (.const K) (.var 0)
    exact (hvalid.and ((pairPaddingNode_arith hACA.1.1.1 K).and
      ((T.rowCondition_arith hACA.1.1.1 0).and
        (U.rowCondition_arith hACA.1.1.1 1)))).comprehension hACA
  valid _ hq := hq.1
  prefix_closed p q hp hq hpq := ⟨hp, pairPaddingNode_prefix hq.2.1 hpq,
    T.rowCondition_prefix hq.2.2.1 hpq, U.rowCondition_prefix hq.2.2.2 hpq⟩

theorem rowCondition_of_path (hACA : ModelsACA0 M S) {r K a q : M}
    (T : WordTree M S r K) {w : CodedWord M S r}
    (hw : T.HasPath (w.row hACA a)) (hq : NodeAgrees K q w) : T.RowCondition a q := by
  intro p hp hvisible hmatch
  apply T.mem_of_hasPath hACA.1.1.1 hw hp
  intro i hi
  exact (hmatch i hi).trans (hq (mPair a i) (hvisible i hi))

theorem hasPath_of_rowCondition (hACA : ModelsACA0 M S) {r K a : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) (w : CodedWord M S r)
    (hrow : ∀ L : M, ∃ c : M, WordPrefix K w L c ∧ T.RowCondition a (mPair L c)) :
    T.HasPath (w.row hACA a) := by
  intro n
  obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr (w.row hACA a) n
  obtain ⟨d, hd, hT⟩ := hrow (rowBound a n)
  refine ⟨c, hc, hT (mPair n c) (hc.isCodedSeq hACA.1.1.1) ?_ ?_⟩
  · intro i hi
    rw [mUnpair1_mPair hACA.1.1.1] at hi ⊢
    exact mPair_lt_rowBound hACA.1.1.1 a hi.le
  · intro i hi
    rw [mUnpair1_mPair hACA.1.1.1] at hi
    rw [mUnpair2_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
    exact (hc.2 i hi).trans (hd.2 (mPair a i) (mPair_lt_rowBound hACA.1.1.1 a hi.le)).symm

theorem product_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T U : WordTree M S r K) (w : CodedWord M S r) :
    (T.product hACA U).HasPath w ↔
      w.PairPadded ∧ T.HasPath (w.row hACA 0) ∧ U.HasPath (w.row hACA 1) := by
  constructor
  · intro hw
    refine ⟨?_, T.hasPath_of_rowCondition hACA hr w ?_, U.hasPath_of_rowCondition hACA hr w ?_⟩
    · intro i h0 h1
      obtain ⟨c, hc, hp⟩ := hw (i + 1)
      have hi : i < mUnpair1 (mPair (i + 1) c) := by
        rw [mUnpair1_mPair hACA.1.1.1]
        exact ExpArith.lt_add_one i
      have heq := hp.2.1 i hi h0 h1
      rw [mUnpair2_mPair hACA.1.1.1] at heq
      exact (hc.2 i (ExpArith.lt_add_one i)).symm.trans heq
    · intro L
      obtain ⟨c, hc, hp⟩ := hw L
      exact ⟨c, hc, hp.2.2.1⟩
    · intro L
      obtain ⟨c, hc, hp⟩ := hw L
      exact ⟨c, hc, hp.2.2.2⟩
  · rintro ⟨hpad, hT, hU⟩ L
    obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr w L
    have hn : NodeAgrees K (mPair L c) w := (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
    refine ⟨c, hc, hc.isCodedSeq hACA.1.1.1, ?_,
      T.rowCondition_of_path hACA hT hn, U.rowCondition_of_path hACA hU hn⟩
    intro i hi h0 h1
    exact (hn i hi).trans (hpad i h0 h1)

theorem product_pair_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T U : WordTree M S r K)
    (w v : CodedWord M S r) :
    (T.product hACA U).HasPath (CodedWord.pair hACA hr0 w v) ↔ T.HasPath w ∧ U.HasPath v := by
  rw [product_hasPath_iff hACA hr, CodedWord.row_pair_zero, CodedWord.row_pair_one]
  exact and_iff_right (CodedWord.pair_padded hACA hr0 w v)

theorem product_hasPath_iff_exists_pair (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T U : WordTree M S r K)
    (w : CodedWord M S r) :
    (T.product hACA U).HasPath w ↔ ∃ u v : CodedWord M S r,
      T.HasPath u ∧ U.HasPath v ∧ CodedWord.pair hACA hr0 u v = w := by
  constructor
  · intro hw
    obtain ⟨hp, hT, hU⟩ := (product_hasPath_iff hACA hr T U w).mp hw
    exact ⟨w.row hACA 0, w.row hACA 1, hT, hU, CodedWord.pair_rows hACA hr0 w hp⟩
  · rintro ⟨u, v, hT, hU, rfl⟩
    exact (product_pair_hasPath_iff hACA hr0 hr T U u v).mpr ⟨hT, hU⟩

theorem triple_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T U V : WordTree M S r K)
    (w v z : CodedWord M S r) :
    ((T.product hACA U).product hACA V).HasPath (CodedWord.triple hACA hr0 w v z) ↔
      T.HasPath w ∧ U.HasPath v ∧ V.HasPath z := by
  simp only [CodedWord.triple, product_pair_hasPath_iff hACA hr0 hr, and_assoc]

theorem product_unbounded_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T U : WordTree M S r K) :
    (T.product hACA U).UnboundedLengths ↔ T.UnboundedLengths ∧ U.UnboundedLengths := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (T.product hACA U).hasPath_of_unbounded hACA h
    obtain ⟨_, hT, hU⟩ := (product_hasPath_iff hACA hr T U w).mp hw
    exact ⟨T.unbounded_of_hasPath hACA.1.1.1 hT, U.unbounded_of_hasPath hACA.1.1.1 hU⟩
  · rintro ⟨hT, hU⟩
    obtain ⟨w, hw⟩ := T.hasPath_of_unbounded hACA hT
    obtain ⟨v, hv⟩ := U.hasPath_of_unbounded hACA hU
    exact (T.product hACA U).unbounded_of_hasPath hACA.1.1.1
      ((product_pair_hasPath_iff hACA hr0 hr T U w v).mpr ⟨hw, hv⟩)

end WordTree

namespace ReindexAction

def timeScale (A : ReindexAction M S) (rate : M) : ReindexAction M S where
  idx n i := A.idx (rate * n) i
  idx_arith := A.idx_comp_arith ((ArithFunction.const rate).mul (.var 0)) (.var 1)
  idx_zero i := by simpa only [mul_zero] using A.idx_zero i
  idx_add n m i := by rw [mul_add, A.idx_add]
  bound n L := A.bound (rate * n) L
  bound_arith := A.bound_comp_arith ((ArithFunction.const rate).mul (.var 0)) (.var 1)
  idx_lt_bound n L i hi := A.idx_lt_bound (rate * n) L i hi

noncomputable def rowProduct (hI0 : ModelsISigma 0 M S)
    (A B : ReindexAction M S) : ReindexAction M S where
  idx n p := if mUnpair1 p = 0 then mPair 0 (A.idx n (mUnpair2 p))
    else if mUnpair1 p = 1 then mPair 1 (B.idx n (mUnpair2 p)) else p
  idx_arith := by
    classical
    have hf := ArithFunction.mUnpair1 hI0 (ArithFunction.var (1 : Fin 2))
    have hs := ArithFunction.mUnpair2 hI0 (ArithFunction.var (1 : Fin 2))
    have hA := ArithFunction.mPair hI0 (ArithFunction.const 0)
      (A.idx_comp_arith (ArithFunction.var 0) hs)
    have hB := ArithFunction.mPair hI0 (ArithFunction.const 1)
      (B.idx_comp_arith (ArithFunction.var 0) hs)
    exact ArithFunction.ite (hf.eq (.const 0)) hA
      (ArithFunction.ite (hf.eq (.const 1)) hB (.var 1))
  idx_zero p := by
    by_cases h0 : mUnpair1 p = 0
    · simp only [ite_eq_left h0, A.idx_zero]
      rw [← h0, mPair_mUnpair hI0]
    · by_cases h1 : mUnpair1 p = 1
      · simp only [ite_eq_right h0, ite_eq_left h1, B.idx_zero]
        rw [← h1, mPair_mUnpair hI0]
      · simp only [ite_eq_right h0, ite_eq_right h1]
  idx_add n m p := by
    by_cases h0 : mUnpair1 p = 0
    · simp only [ite_eq_left h0, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
        ite_true, A.idx_add]
    · by_cases h1 : mUnpair1 p = 1
      · simp only [ite_eq_right h0, ite_eq_left h1, mUnpair1_mPair hI0,
          mUnpair2_mPair hI0, one_ne_zero, ite_false, ite_true, B.idx_add]
      · simp only [ite_eq_right h0, ite_eq_right h1]
  bound n L := rowBound 0 (A.bound n L) + rowBound 1 (B.bound n L) + L
  bound_arith := ((ArithFunction.rowBound (.const 0) A.bound_arith).add
    (ArithFunction.rowBound (.const 1) B.bound_arith)).add (.var 1)
  idx_lt_bound n L p hp := by
    have hcol : mUnpair2 p < L :=
      ((le_mPair_right hI0 (mUnpair1 p) (mUnpair2 p)).trans_eq (mPair_mUnpair hI0 p)).trans_lt hp
    split_ifs
    · exact (mPair_lt_rowBound hI0 0 (A.idx_lt_bound n L _ hcol).le).trans_le
        (le_trans le_self_add le_self_add)
    · exact (mPair_lt_rowBound hI0 1 (B.idx_lt_bound n L _ hcol).le).trans_le
        (le_trans le_add_self le_self_add)
    · exact hp.trans_le le_add_self

@[simp] theorem rowProduct_idx_zero (hI0 : ModelsISigma 0 M S)
    (A B : ReindexAction M S) (n i : M) :
    (rowProduct hI0 A B).idx n (mPair 0 i) = mPair 0 (A.idx n i) := by
  simp only [rowProduct, mUnpair1_mPair hI0, mUnpair2_mPair hI0, ite_true]

@[simp] theorem rowProduct_idx_one (hI0 : ModelsISigma 0 M S)
    (A B : ReindexAction M S) (n i : M) :
    (rowProduct hI0 A B).idx n (mPair 1 i) = mPair 1 (B.idx n i) := by
  simp only [rowProduct, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
    one_ne_zero, ite_false, ite_true]

theorem rowProduct_idx_unused (hI0 : ModelsISigma 0 M S)
    (A B : ReindexAction M S) (n p : M) (h0 : mUnpair1 p ≠ 0) (h1 : mUnpair1 p ≠ 1) :
    (rowProduct hI0 A B).idx n p = p := by
  simp only [rowProduct, ite_eq_right h0, ite_eq_right h1]

theorem rowProduct_row_zero (hACA : ModelsACA0 M S)
    (A B : ReindexAction M S) {r : M} (n : M) (w : CodedWord M S r) :
    CodedWord.row hACA 0 ((rowProduct hACA.1.1.1 A B).act hACA n w) =
      A.act hACA n (w.row hACA 0) := by
  apply CodedWord.ext
  intro i
  exact congrArg w.val (rowProduct_idx_zero hACA.1.1.1 A B n i)

theorem rowProduct_row_one (hACA : ModelsACA0 M S)
    (A B : ReindexAction M S) {r : M} (n : M) (w : CodedWord M S r) :
    CodedWord.row hACA 1 ((rowProduct hACA.1.1.1 A B).act hACA n w) =
      B.act hACA n (w.row hACA 1) := by
  apply CodedWord.ext
  intro i
  exact congrArg w.val (rowProduct_idx_one hACA.1.1.1 A B n i)

theorem rowProduct_padded (hACA : ModelsACA0 M S)
    (A B : ReindexAction M S) {r : M} (n : M) {w : CodedWord M S r}
    (hw : w.PairPadded) : ((rowProduct hACA.1.1.1 A B).act hACA n w).PairPadded := by
  intro p h0 h1
  rw [act_apply, rowProduct_idx_unused hACA.1.1.1 A B n p h0 h1]
  exact hw p h0 h1

theorem rowProduct_act (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (A B : ReindexAction M S) (n : M) (w v : CodedWord M S r) :
    (rowProduct hACA.1.1.1 A B).act hACA n (CodedWord.pair hACA hr w v) =
      CodedWord.pair hACA hr (A.act hACA n w) (B.act hACA n v) := by
  have hpad := rowProduct_padded hACA A B n (CodedWord.pair_padded hACA hr w v)
  have h := CodedWord.pair_rows hACA hr
    ((rowProduct hACA.1.1.1 A B).act hACA n (CodedWord.pair hACA hr w v)) hpad
  rw [rowProduct_row_zero, rowProduct_row_one, CodedWord.row_pair_zero,
    CodedWord.row_pair_one] at h
  exact h.symm

noncomputable def skewShift (hI0 : ModelsISigma 0 M S) : ReindexAction M S :=
  rowProduct hI0 oneSidedShift (oneSidedShift.timeScale 2)

noncomputable def diagonalShift (hI0 : ModelsISigma 0 M S) : ReindexAction M S :=
  rowProduct hI0 oneSidedShift oneSidedShift

end ReindexAction

namespace CodedReindexMap

def comp (P Q : CodedReindexMap M S) : CodedReindexMap M S where
  idx i := Q.idx (P.idx i)
  idx_arith := Q.idx_comp_arith P.idx_arith
  bound L := Q.bound (P.bound L)
  bound_arith := Q.bound_comp_arith P.bound_arith
  idx_lt_bound L i hi := Q.idx_lt_bound _ _ (P.idx_lt_bound L i hi)

@[simp] theorem comp_act (P Q : CodedReindexMap M S) (hACA : ModelsACA0 M S)
    {r : M} (w : CodedWord M S r) :
    (P.comp Q).act hACA w = P.act hACA (Q.act hACA w) := CodedWord.ext (fun _ ↦ rfl)

noncomputable def selectRows (hI0 : ModelsISigma 0 M S)
    (P Q : CodedReindexMap M S) : CodedReindexMap M S where
  idx p := if mUnpair1 p = 0 then P.idx (mUnpair2 p)
    else if mUnpair1 p = 1 then Q.idx (mUnpair2 p) else p
  idx_arith := by
    classical
    have hf := ArithFunction.mUnpair1 hI0 (ArithFunction.var (0 : Fin 1))
    have hs := ArithFunction.mUnpair2 hI0 (ArithFunction.var (0 : Fin 1))
    exact ArithFunction.ite (hf.eq (.const 0)) (P.idx_comp_arith hs)
      (ArithFunction.ite (hf.eq (.const 1)) (Q.idx_comp_arith hs) (.var 0))
  bound L := P.bound L + Q.bound L + L
  bound_arith := (P.bound_arith.add Q.bound_arith).add (.var 0)
  idx_lt_bound L p hp := by
    have hc := (mUnpair2_le_self hI0 p).trans_lt hp
    split_ifs
    · exact (P.idx_lt_bound L _ hc).trans_le (le_trans le_self_add le_self_add)
    · exact (Q.idx_lt_bound L _ hc).trans_le (le_trans le_add_self le_self_add)
    · exact hp.trans_le le_add_self

theorem selectRows_act (hACA : ModelsACA0 M S) (P Q : CodedReindexMap M S)
    {r : M} (hr : 0 < r) (w : CodedWord M S r) (hw : w.PairPadded) :
    (selectRows hACA.1.1.1 P Q).act hACA w =
      CodedWord.pair hACA hr (P.act hACA w) (Q.act hACA w) := by
  apply CodedWord.ext
  intro p
  by_cases h0 : mUnpair1 p = 0
  · simp only [act_apply, selectRows, CodedWord.pair_apply, ite_eq_left h0]
  · by_cases h1 : mUnpair1 p = 1
    · simp only [act_apply, selectRows, CodedWord.pair_apply, ite_eq_right h0, ite_eq_left h1]
    · simpa only [act_apply, selectRows, CodedWord.pair_apply, ite_eq_right h0, ite_eq_right h1]
        using hw p h0 h1

noncomputable def tripleFirstThird (hI0 : ModelsISigma 0 M S) : CodedReindexMap M S :=
  selectRows hI0 ((row hI0 0).comp (row hI0 0)) (row hI0 1)

noncomputable def tripleSecondThird (hI0 : ModelsISigma 0 M S) : CodedReindexMap M S :=
  selectRows hI0 ((row hI0 1).comp (row hI0 0)) (row hI0 1)

@[simp] theorem tripleFirstThird_act (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v z : CodedWord M S r) :
    (tripleFirstThird hACA.1.1.1).act hACA (CodedWord.triple hACA hr w v z) =
      CodedWord.pair hACA hr w z := by
  have hpad : (CodedWord.triple hACA hr w v z).PairPadded :=
    CodedWord.pair_padded hACA hr (CodedWord.pair hACA hr w v) z
  have h := selectRows_act hACA ((row hACA.1.1.1 0).comp (row hACA.1.1.1 0))
    (row hACA.1.1.1 1) hr (CodedWord.triple hACA hr w v z) hpad
  rw [comp_act] at h
  change (tripleFirstThird hACA.1.1.1).act hACA (CodedWord.triple hACA hr w v z) =
    CodedWord.pair hACA hr
      (CodedWord.row hACA 0 (CodedWord.row hACA 0 (CodedWord.triple hACA hr w v z)))
      (CodedWord.row hACA 1 (CodedWord.triple hACA hr w v z)) at h
  rw [CodedWord.triple_first, CodedWord.triple_third] at h
  exact h

@[simp] theorem tripleSecondThird_act (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (w v z : CodedWord M S r) :
    (tripleSecondThird hACA.1.1.1).act hACA (CodedWord.triple hACA hr w v z) =
      CodedWord.pair hACA hr v z := by
  have hpad : (CodedWord.triple hACA hr w v z).PairPadded :=
    CodedWord.pair_padded hACA hr (CodedWord.pair hACA hr w v) z
  have h := selectRows_act hACA ((row hACA.1.1.1 1).comp (row hACA.1.1.1 0))
    (row hACA.1.1.1 1) hr (CodedWord.triple hACA hr w v z) hpad
  rw [comp_act] at h
  change (tripleSecondThird hACA.1.1.1).act hACA (CodedWord.triple hACA hr w v z) =
    CodedWord.pair hACA hr
      (CodedWord.row hACA 1 (CodedWord.row hACA 0 (CodedWord.triple hACA hr w v z)))
      (CodedWord.row hACA 1 (CodedWord.triple hACA hr w v z)) at h
  rw [CodedWord.triple_second, CodedWord.triple_third] at h
  exact h

theorem row_zero_semiconjugates (hI0 : ModelsISigma 0 M S)
    (A B : ReindexAction M S) :
    (row hI0 0).Semiconjugates (ReindexAction.rowProduct hI0 A B) A :=
  ReindexAction.rowProduct_idx_zero hI0 A B

theorem row_one_semiconjugates (hI0 : ModelsISigma 0 M S)
    (A B : ReindexAction M S) :
    (row hI0 1).Semiconjugates (ReindexAction.rowProduct hI0 A B) B :=
  ReindexAction.rowProduct_idx_one hI0 A B

end CodedReindexMap

namespace WordTree

theorem product_forwardInvariant (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T U : WordTree M S r K) (A B : ReindexAction M S)
    (hT : T.ForwardInvariant hACA A) (hU : U.ForwardInvariant hACA B) :
    (T.product hACA U).ForwardInvariant hACA (ReindexAction.rowProduct hACA.1.1.1 A B) := by
  intro w hw n
  obtain ⟨hpad, hwT, hwU⟩ := (product_hasPath_iff hACA hr T U w).mp hw
  apply (product_hasPath_iff hACA hr T U _).mpr
  refine ⟨ReindexAction.rowProduct_padded hACA A B n hpad, ?_, ?_⟩
  · rw [ReindexAction.rowProduct_row_zero]
    exact hT _ hwT n
  · rw [ReindexAction.rowProduct_row_one]
    exact hU _ hwU n

end WordTree

end BoundedHindman
