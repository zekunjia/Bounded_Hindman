import Bounded_Hindman.ClosedRelations
import Bounded_Hindman.SignedWords

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace RegionalRelation

noncomputable def index (n m i : M) : M :=
  mPair (mUnpair1 i + n) (mUnpair2 i + m)

def windowBound (n m s : M) : M := rowBound (s + n) (s + m)

theorem index_arith (hI0 : ModelsISigma 0 M S) :
    ArithFunction S (fun v : Fin 3 → M ↦ index (v 0) (v 1) (v 2)) :=
  ArithFunction.mPair hI0
    ((ArithFunction.mUnpair1 hI0 (.var 2)).add (.var 0))
    ((ArithFunction.mUnpair2 hI0 (.var 2)).add (.var 1))

theorem index_lt_bound (hI0 : ModelsISigma 0 M S) (n m : M) {s i : M} (hi : i < s) :
    index n m i < windowBound n m s :=
  mPair_lt_rowBound_of_le hI0
    (add_le_add ((mUnpair1_le_self hI0 i).trans hi.le) le_rfl)
    (add_le_add ((mUnpair2_le_self hI0 i).trans hi.le) le_rfl)

theorem shift_apply_index (hACA : ModelsACA0 M S) {r : M} (n m : M)
    (w : CodedWord M S r) (i : M) : SignedWords.shift hACA n m w i = w (index n m i) := by
  have h := SignedWords.shift_apply_pair hACA n m w (mUnpair1 i) (mUnpair2 i)
  rw [mPair_mUnpair hACA.1.1.1] at h
  exact h

theorem shift_agree (hACA : ModelsACA0 M S) {r s : M} (n m : M)
    {w v : CodedWord M S r} (h : WordAgree w v (windowBound n m s)) :
    WordAgree (SignedWords.shift hACA n m w) (SignedWords.shift hACA n m v) s := by
  intro i hi
  rw [shift_apply_index, shift_apply_index]
  exact h _ (index_lt_bound hACA.1.1.1 n m hi)

def Witness (hACA : ModelsACA0 M S) {r K : M} (T : WordTree M S r K)
    (s : M) (x y : CodedWord M S r) : Prop :=
  ∃ u v : CodedWord M S r, T.HasPath u ∧ T.HasPath v ∧ ∃ n m : M,
    WordAgree u x s ∧ WordAgree v y s ∧
    WordAgree (SignedWords.shift hACA n m u) (SignedWords.shift hACA n m v) s

def Related (hACA : ModelsACA0 M S) {r K : M} (T : WordTree M S r K)
    (x y : CodedWord M S r) : Prop := ∀ s : M, Witness hACA T s x y

def PositiveProximal (hACA : ModelsACA0 M S) {r : M}
    (x y : CodedWord M S r) : Prop :=
  ∀ s B : M, ∃ n : M, B < n ∧
    WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA n x)
      ((SignedWords.positiveShift hACA.1.1.1).act hACA n y) s

def NotThickSensitive (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : Prop :=
  ∀ s : M, ∃ p : M, T.Live p ∧ ∃ D : Set M, D ∈ S ∧ ∃ R : M,
    0 < R ∧ (∀ B : M, ∃ n : M, B < n ∧ n ≤ B + R ∧ n ∈ D) ∧
    ∀ n ∈ D, ∀ u v : CodedWord M S r,
      T.HasPath u → NodeAgrees K p u → T.HasPath v → NodeAgrees K p v →
      WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA n u)
        ((SignedWords.positiveShift hACA.1.1.1).act hACA n v) s

def FiniteWitness {r K : M} (T : WordTree M S r K) (s q : M) : Prop :=
  ∃ n m p₀ p₁ : M, T.Live p₀ ∧ T.Live p₁ ∧
    s ≤ mUnpair1 p₀ ∧ s ≤ mUnpair1 p₁ ∧ ∀ i < s,
      index n m i < mUnpair1 p₀ ∧ index n m i < mUnpair1 p₁ ∧
      seqAt K (mUnpair2 p₀) (index n m i) = seqAt K (mUnpair2 p₁) (index n m i) ∧
      (mPair 0 i < mUnpair1 q → seqAt K (mUnpair2 p₀) i =
        seqAt K (mUnpair2 q) (mPair 0 i)) ∧
      (mPair 1 i < mUnpair1 q → seqAt K (mUnpair2 p₁) i =
        seqAt K (mUnpair2 q) (mPair 1 i))

theorem finiteWitness_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ FiniteWitness T (v 0) (v 1)) := by
  have hidx : ArithFunction S (fun v : Fin 7 → M ↦ index (v 2) (v 3) (v 6)) :=
    (index_arith hI0).reindex ![2, 3, 6]
  have hlen0 : ArithFunction S (fun v : Fin 7 → M ↦ mUnpair1 (v 4)) :=
    ArithFunction.mUnpair1 hI0 (.var 4)
  have hlen1 : ArithFunction S (fun v : Fin 7 → M ↦ mUnpair1 (v 5)) :=
    ArithFunction.mUnpair1 hI0 (.var 5)
  have hlenq : ArithFunction S (fun v : Fin 7 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (.var 1)
  have hcode0 : ArithFunction S (fun v : Fin 7 → M ↦ mUnpair2 (v 4)) :=
    ArithFunction.mUnpair2 hI0 (.var 4)
  have hcode1 : ArithFunction S (fun v : Fin 7 → M ↦ mUnpair2 (v 5)) :=
    ArithFunction.mUnpair2 hI0 (.var 5)
  have hcodeq : ArithFunction S (fun v : Fin 7 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (.var 1)
  have hrow0 : ArithFunction S (fun v : Fin 7 → M ↦ mPair 0 (v 6)) :=
    ArithFunction.mPair hI0 (.const 0) (.var 6)
  have hrow1 : ArithFunction S (fun v : Fin 7 → M ↦ mPair 1 (v 6)) :=
    ArithFunction.mPair hI0 (.const 1) (.var 6)
  have hshift := (ArithFunction.seqAt hI0 (.const K) hcode0 hidx).eq
    (ArithFunction.seqAt hI0 (.const K) hcode1 hidx)
  have hinput0 := (ArithFunction.seqAt hI0 (.const K) hcode0 (.var 6)).eq
    (ArithFunction.seqAt hI0 (.const K) hcodeq hrow0)
  have hinput1 := (ArithFunction.seqAt hI0 (.const K) hcode1 (.var 6)).eq
    (ArithFunction.seqAt hI0 (.const K) hcodeq hrow1)
  have hbody := (hidx.lt hlen0).and ((hidx.lt hlen1).and
    (hshift.and (((hrow0.lt hlenq).imp hinput0).and ((hrow1.lt hlenq).imp hinput1))))
  have hall := (((ArithFunction.var (6 : Fin 7)).lt (.var 0)).imp hbody).all
  have hlive0 : ArithDefinable S (fun v : Fin 6 → M ↦ T.Live (v 4)) :=
    T.live_definable hI0 (.var 4)
  have hlive1 : ArithDefinable S (fun v : Fin 6 → M ↦ T.Live (v 5)) :=
    T.live_definable hI0 (.var 5)
  have hbound0 : ArithDefinable S (fun v : Fin 6 → M ↦ v 0 ≤ mUnpair1 (v 4)) :=
    (ArithFunction.var 0).le (ArithFunction.mUnpair1 hI0 (.var 4))
  have hbound1 : ArithDefinable S (fun v : Fin 6 → M ↦ v 0 ≤ mUnpair1 (v 5)) :=
    (ArithFunction.var 0).le (ArithFunction.mUnpair1 hI0 (.var 5))
  exact (hlive0.and (hlive1.and (hbound0.and (hbound1.and hall)))).ex.ex.ex.ex.congr
    (fun _ ↦ Iff.rfl)

theorem finiteWitness_prefix {r K s p q : M} (T : WordTree M S r K)
    (hq : FiniteWitness T s q) (hpq : IsSeqPrefixM K p q) : FiniteWitness T s p := by
  obtain ⟨n, m, p₀, p₁, h0, h1, hs0, hs1, hmatch⟩ := hq
  refine ⟨n, m, p₀, p₁, h0, h1, hs0, hs1, fun i hi ↦ ?_⟩
  obtain ⟨hi0, hi1, heq, hq0, hq1⟩ := hmatch i hi
  exact ⟨hi0, hi1, heq,
    fun h ↦ (hq0 (h.trans_le hpq.1)).trans (hpq.2 _ h).symm,
    fun h ↦ (hq1 (h.trans_le hpq.1)).trans (hpq.2 _ h).symm⟩

theorem finiteWitness_of_witness (hACA : ModelsACA0 M S) {r K s q : M}
    (T : WordTree M S r K) {w : CodedWord M S r} (hq : NodeAgrees K q w)
    (h : Witness hACA T s (w.row hACA 0) (w.row hACA 1)) : FiniteWitness T s q := by
  obtain ⟨u, v, hu, hv, n, m, hux, hvy, hmeet⟩ := h
  let L := s + windowBound n m s
  obtain ⟨c, hc, _⟩ := hu L
  obtain ⟨d, hd, _⟩ := hv L
  have hcpu : NodeAgrees K (mPair L c) u := (nodeAgrees_pair_iff hACA.1.1.1 u).mpr hc.2
  have hdpv : NodeAgrees K (mPair L d) v := (nodeAgrees_pair_iff hACA.1.1.1 v).mpr hd.2
  refine ⟨n, m, mPair L c, mPair L d,
    T.live_of_path hACA (hc.isCodedSeq hACA.1.1.1) hu hcpu,
    T.live_of_path hACA (hd.isCodedSeq hACA.1.1.1) hv hdpv, ?_, ?_, ?_⟩
  · rw [mUnpair1_mPair hACA.1.1.1]
    exact le_self_add
  · rw [mUnpair1_mPair hACA.1.1.1]
    exact le_self_add
  · intro i hi
    have hii : i < L := hi.trans_le le_self_add
    have hidx : index n m i < L := (index_lt_bound hACA.1.1.1 n m hi).trans_le le_add_self
    rw [mUnpair1_mPair hACA.1.1.1, mUnpair1_mPair hACA.1.1.1,
      mUnpair2_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
    refine ⟨hidx, hidx, ?_, ?_, ?_⟩
    · have hm := hmeet i hi
      rw [shift_apply_index, shift_apply_index] at hm
      exact (hc.2 _ hidx).trans (hm.trans (hd.2 _ hidx).symm)
    · intro hvisible
      exact (hc.2 i hii).trans ((hux i hi).trans (hq _ hvisible).symm)
    · intro hvisible
      exact (hd.2 i hii).trans ((hvy i hi).trans (hq _ hvisible).symm)

theorem witness_of_finiteWitness (hACA : ModelsACA0 M S) {r K s q : M}
    (T : WordTree M S r K) {w : CodedWord M S r} (hq : NodeAgrees K q w)
    (hcover : ∀ i < s, mPair 0 i < mUnpair1 q ∧ mPair 1 i < mUnpair1 q)
    (h : FiniteWitness T s q) : Witness hACA T s (w.row hACA 0) (w.row hACA 1) := by
  obtain ⟨n, m, p₀, p₁, h0, h1, hs0, hs1, hmatch⟩ := h
  obtain ⟨u, hu, hpu⟩ := T.exists_path_of_live hACA h0
  obtain ⟨v, hv, hpv⟩ := T.exists_path_of_live hACA h1
  refine ⟨u, v, hu, hv, n, m, ?_, ?_, ?_⟩
  · intro i hi
    have hh := hmatch i hi
    exact (hpu i (hi.trans_le hs0)).symm.trans
      ((hh.2.2.2.1 (hcover i hi).1).trans (hq _ (hcover i hi).1))
  · intro i hi
    have hh := hmatch i hi
    exact (hpv i (hi.trans_le hs1)).symm.trans
      ((hh.2.2.2.2 (hcover i hi).2).trans (hq _ (hcover i hi).2))
  · intro i hi
    have hh := hmatch i hi
    rw [shift_apply_index, shift_apply_index]
    exact (hpu _ hh.1).symm.trans (hh.2.2.1.trans (hpv _ hh.2.1))

noncomputable def tree (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : WordTree M S r K where
  nodes := {q | q ∈ (T.product hACA T).nodes ∧ ∀ s : M, FiniteWitness T s q}
  coded := by
    have htest : ArithDefinable S (fun v : Fin 2 → M ↦ FiniteWitness T (v 1) (v 0)) :=
      (finiteWitness_arith hACA.1.1.1 T).reindex ![1, 0]
    exact ((ArithDefinable.mem (T.product hACA T).coded (0 : Fin 1)).and htest.all).comprehension hACA
  valid q hq := (T.product hACA T).valid q hq.1
  prefix_closed p q hp hq hpq :=
    ⟨(T.product hACA T).prefix_closed p q hp hq.1 hpq,
      fun s ↦ finiteWitness_prefix T (hq.2 s) hpq⟩

theorem tree_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) :
    (tree hACA T).HasPath w ↔ (T.product hACA T).HasPath w ∧
      Related hACA T (w.row hACA 0) (w.row hACA 1) := by
  constructor
  · intro hw
    refine ⟨fun L ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨c, hc, hmem⟩ := hw L
      exact ⟨c, hc, hmem.1⟩
    · let L := rowBound 0 s + rowBound 1 s
      obtain ⟨c, hc, hmem⟩ := hw L
      have hn := (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
      apply witness_of_finiteWitness hACA T hn ?_ (hmem.2 s)
      intro i hi
      rw [mUnpair1_mPair hACA.1.1.1]
      exact ⟨(mPair_lt_rowBound hACA.1.1.1 0 hi.le).trans_le le_self_add,
        (mPair_lt_rowBound hACA.1.1.1 1 hi.le).trans_le le_add_self⟩
  · rintro ⟨hw, hQ⟩ L
    obtain ⟨c, hc, hmem⟩ := hw L
    exact ⟨c, hc, hmem, fun s ↦ finiteWitness_of_witness hACA T
      ((nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2) (hQ s)⟩

theorem tree_pair_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (x y : CodedWord M S r) :
    (tree hACA T).HasPath (CodedWord.pair hACA hr0 x y) ↔
      T.HasPath x ∧ T.HasPath y ∧ Related hACA T x y := by
  rw [tree_hasPath_iff, WordTree.product_pair_hasPath_iff hACA hr0 hr,
    CodedWord.row_pair_zero, CodedWord.row_pair_one, and_assoc]

theorem tree_path_padded (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) {w : CodedWord M S r}
    (hw : (tree hACA T).HasPath w) : w.PairPadded :=
  ((T.product_hasPath_iff hACA hr T w).mp ((tree_hasPath_iff hACA T w).mp hw).1).1

theorem Witness.mono (hACA : ModelsACA0 M S) {r K s t : M}
    {T : WordTree M S r K} {x y : CodedWord M S r}
    (h : Witness hACA T t x y) (hst : s ≤ t) : Witness hACA T s x y := by
  obtain ⟨u, v, hu, hv, n, m, hx, hy, hm⟩ := h
  exact ⟨u, v, hu, hv, n, m, hx.mono hst, hy.mono hst, hm.mono hst⟩

theorem Related.refl (hACA : ModelsACA0 M S) {r K : M}
    {T : WordTree M S r K} {x : CodedWord M S r} (hx : T.HasPath x) :
    Related hACA T x x := fun s ↦
  ⟨x, x, hx, hx, 0, 0, WordAgree.refl _ s, WordAgree.refl _ s, WordAgree.refl _ s⟩

theorem Related.symm (hACA : ModelsACA0 M S) {r K : M}
    {T : WordTree M S r K} {x y : CodedWord M S r}
    (h : Related hACA T x y) : Related hACA T y x := by
  intro s
  obtain ⟨u, v, hu, hv, n, m, hx, hy, hm⟩ := h s
  exact ⟨v, u, hv, hu, n, m, hy, hx, hm.symm⟩

theorem Related.paths (hACA : ModelsACA0 M S) {r K : M}
    {T : WordTree M S r K} {x y : CodedWord M S r}
    (h : Related hACA T x y) : T.HasPath x ∧ T.HasPath y := by
  constructor
  · intro s
    obtain ⟨u, _, hu, _, _, _, hx, _, _⟩ := h s
    obtain ⟨c, hc, hcT⟩ := hu s
    exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hx i hi)⟩, hcT⟩
  · intro s
    obtain ⟨_, v, _, hv, _, _, _, hy, _⟩ := h s
    obtain ⟨c, hc, hcT⟩ := hv s
    exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hy i hi)⟩, hcT⟩

theorem related_iff_tree_path (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (x y : CodedWord M S r) :
    Related hACA T x y ↔ (tree hACA T).HasPath (CodedWord.pair hACA hr0 x y) := by
  rw [tree_pair_hasPath_iff hACA hr0 hr]
  exact ⟨fun h ↦ ⟨(h.paths hACA).1, (h.paths hACA).2, h⟩, fun h ↦ h.2.2⟩

theorem PositiveProximal.related (hACA : ModelsACA0 M S) {r K : M}
    {T : WordTree M S r K} {x y : CodedWord M S r}
    (hx : T.HasPath x) (hy : T.HasPath y) (h : PositiveProximal hACA x y) :
    Related hACA T x y := by
  intro s
  obtain ⟨n, _, hn⟩ := h s 0
  refine ⟨x, y, hx, hy, n, 0, WordAgree.refl _ _, WordAgree.refl _ _, ?_⟩
  simpa only [SignedWords.shift, ReindexAction.act_zero] using hn

theorem shift_commute (hACA : ModelsACA0 M S) {r : M} (a b n m : M)
    (w : CodedWord M S r) :
    SignedWords.shift hACA a b (SignedWords.shift hACA n m w) =
      SignedWords.shift hACA n m (SignedWords.shift hACA a b w) := by
  rw [← SignedWords.shift_add, add_comm a n, add_comm b m, SignedWords.shift_add]

theorem Related.shift (hACA : ModelsACA0 M S) {r K : M}
    {T : WordTree M S r K}
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ a b : M,
      T.HasPath (SignedWords.shift hACA a b w))
    {x y : CodedWord M S r} (h : Related hACA T x y) (a b : M) :
    Related hACA T (SignedWords.shift hACA a b x) (SignedWords.shift hACA a b y) := by
  intro s
  obtain ⟨u, v, hu, hv, n, m, hx, hy, hm⟩ := h (windowBound a b s)
  refine ⟨SignedWords.shift hACA a b u, SignedWords.shift hACA a b v,
    hInv u hu a b, hInv v hv a b, n, m,
    shift_agree hACA a b hx, shift_agree hACA a b hy, ?_⟩
  have heq := shift_agree hACA a b hm
  simpa only [shift_commute hACA a b n m] using heq

theorem exists_separated_shift (hACA : ModelsACA0 M S) {r : M}
    {x y : CodedWord M S r} (h : ¬ PositiveProximal hACA x y) :
    ∃ s b : M, ∀ i : M, ¬ WordAgree
      ((SignedWords.positiveShift hACA.1.1.1).act hACA i
        ((SignedWords.positiveShift hACA.1.1.1).act hACA b x))
      ((SignedWords.positiveShift hACA.1.1.1).act hACA i
        ((SignedWords.positiveShift hACA.1.1.1).act hACA b y)) s := by
  classical
  simp only [PositiveProximal, not_forall, not_exists, not_and] at h
  obtain ⟨s, B, hsep⟩ := h
  refine ⟨s, B + 1, fun i ↦ ?_⟩
  have hn : B < i + (B + 1) := (ExpArith.lt_add_one B).trans_le le_add_self
  have hs := hsep (i + (B + 1)) hn
  simpa only [ReindexAction.act_add] using hs

end RegionalRelation

end BoundedHindman
