import Bounded_Hindman.CodedWords

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def NodeCompatible (K p q : M) : Prop :=
  ∀ i : M, i < mUnpair1 p → i < mUnpair1 q →
    seqAt K (mUnpair2 p) i = seqAt K (mUnpair2 q) i

namespace ArithDefinable

theorem codedSeq (hI0 : ModelsISigma 0 M S) {n : ℕ}
    {r K p : (Fin n → M) → M} (hr : ArithFunction S r)
    (hK : ArithFunction S K) (hp : ArithFunction S p) :
    ArithDefinable S (fun v ↦ IsCodedSeqM (r v) (K v) (p v)) := by
  have hlen := ArithFunction.mUnpair1 hI0 hp
  have hcode := ArithFunction.mUnpair2 hI0 hp
  have hb := hcode.lt ((hK.mul hlen).exp2)
  have hpos := (ArithFunction.var (Fin.last n)).lt (hlen.reindex Fin.castSucc)
  have hval := (ArithFunction.seqAt hI0 (hK.reindex Fin.castSucc)
    (hcode.reindex Fin.castSucc) (ArithFunction.var (Fin.last n))).lt
      (hr.reindex Fin.castSucc)
  exact (hb.and (hpos.imp hval).all).congr (fun v ↦ by
    simp only [IsCodedSeqM, Fin.snoc_comp_castSucc, Fin.snoc_last])

theorem seqPrefix (hI0 : ModelsISigma 0 M S) {n : ℕ}
    {K p q : (Fin n → M) → M} (hK : ArithFunction S K)
    (hp : ArithFunction S p) (hq : ArithFunction S q) :
    ArithDefinable S (fun v ↦ IsSeqPrefixM (K v) (p v) (q v)) := by
  have hpl := ArithFunction.mUnpair1 hI0 hp
  have hql := ArithFunction.mUnpair1 hI0 hq
  have hpc := ArithFunction.mUnpair2 hI0 hp
  have hqc := ArithFunction.mUnpair2 hI0 hq
  have hpos := (ArithFunction.var (Fin.last n)).lt (hpl.reindex Fin.castSucc)
  have hval := (ArithFunction.seqAt hI0 (hK.reindex Fin.castSucc)
    (hpc.reindex Fin.castSucc) (ArithFunction.var (Fin.last n))).eq
      (ArithFunction.seqAt hI0 (hK.reindex Fin.castSucc)
        (hqc.reindex Fin.castSucc) (ArithFunction.var (Fin.last n)))
  exact ((hpl.le hql).and (hpos.imp hval).all).congr (fun v ↦ by
    simp only [IsSeqPrefixM, Fin.snoc_comp_castSucc, Fin.snoc_last])

theorem nodeCompatible (hI0 : ModelsISigma 0 M S) {n : ℕ}
    {K p q : (Fin n → M) → M} (hK : ArithFunction S K)
    (hp : ArithFunction S p) (hq : ArithFunction S q) :
    ArithDefinable S (fun v ↦ NodeCompatible (K v) (p v) (q v)) := by
  have hpl := ArithFunction.mUnpair1 hI0 hp
  have hql := ArithFunction.mUnpair1 hI0 hq
  have hpc := ArithFunction.mUnpair2 hI0 hp
  have hqc := ArithFunction.mUnpair2 hI0 hq
  have hpos := (ArithFunction.var (Fin.last n)).lt (hpl.reindex Fin.castSucc)
  have hpos' := (ArithFunction.var (Fin.last n)).lt (hql.reindex Fin.castSucc)
  have hval := (ArithFunction.seqAt hI0 (hK.reindex Fin.castSucc)
    (hpc.reindex Fin.castSucc) (ArithFunction.var (Fin.last n))).eq
      (ArithFunction.seqAt hI0 (hK.reindex Fin.castSucc)
        (hqc.reindex Fin.castSucc) (ArithFunction.var (Fin.last n)))
  exact (hpos.imp (hpos'.imp hval)).all.congr (fun v ↦ by
    simp only [NodeCompatible, Fin.snoc_comp_castSucc, Fin.snoc_last])

end ArithDefinable

theorem seqPrefix_refl (K p : M) : IsSeqPrefixM K p p := ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem seqPrefix_trans {K p q r : M} (hpq : IsSeqPrefixM K p q)
    (hqr : IsSeqPrefixM K q r) : IsSeqPrefixM K p r :=
  ⟨hpq.1.trans hqr.1, fun i hi ↦ (hpq.2 i hi).trans (hqr.2 i (hi.trans_le hpq.1))⟩

namespace WordTree

def inter (hRCA : ModelsRCA0 M S) {r K : M}
    (T U : WordTree M S r K) : WordTree M S r K where
  nodes := T.nodes ∩ U.nodes
  coded := ModelsDelta1CA.inter_mem hRCA.1.2 T.coded U.coded
  valid := fun p hp ↦ T.valid p hp.1
  prefix_closed := fun p q hp hq hpq ↦
    ⟨T.prefix_closed p q hp hq.1 hpq, U.prefix_closed p q hp hq.2 hpq⟩

theorem hasPath_inter_iff (hRCA : ModelsRCA0 M S) {r K : M}
    (T U : WordTree M S r K) (w : CodedWord M S r) :
    (T.inter hRCA U).HasPath w ↔ T.HasPath w ∧ U.HasPath w := by
  constructor
  · intro h
    constructor
    · intro n
      obtain ⟨c, hc, hT, _⟩ := h n
      exact ⟨c, hc, hT⟩
    · intro n
      obtain ⟨c, hc, _, hU⟩ := h n
      exact ⟨c, hc, hU⟩
  · rintro ⟨hT, hU⟩ n
    obtain ⟨c, hc, hcT⟩ := hT n
    exact ⟨c, hc, hcT, U.mem_of_hasPath hRCA.1.1 hU (hc.isCodedSeq hRCA.1.1)
      ((nodeAgrees_pair_iff hRCA.1.1 w).mpr hc.2)⟩

def exclude (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) : WordTree M S r K where
  nodes := {q | q ∈ T.nodes ∧ ¬ IsSeqPrefixM K p q}
  coded := by
    have hmem := ArithDefinable.mem T.coded (0 : Fin 1)
    have hpre := ArithDefinable.seqPrefix hACA.1.1.1
      (ArithFunction.const K) (ArithFunction.const p) (ArithFunction.var (0 : Fin 1))
    exact (hmem.and hpre.not).comprehension hACA
  valid := fun q hq ↦ T.valid q hq.1
  prefix_closed := fun q q' hq hq' hqq' ↦
    ⟨T.prefix_closed q q' hq hq'.1 hqq',
      fun hpq ↦ hq'.2 (seqPrefix_trans hpq hqq')⟩

theorem hasPath_exclude_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) (w : CodedWord M S r) :
    (T.exclude hACA p).HasPath w ↔ T.HasPath w ∧ ¬ NodeAgrees K p w := by
  constructor
  · intro h
    refine ⟨fun n ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨c, hc, hT, _⟩ := h n
      exact ⟨c, hc, hT⟩
    · obtain ⟨c, hc, _, hnot⟩ := h (mUnpair1 p)
      apply hnot
      rw [isSeqPrefixM_iff, mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
      exact ⟨le_rfl, fun i hi ↦ (hp i hi).trans (hc.2 i hi).symm⟩
  · rintro ⟨hT, hp⟩ n
    obtain ⟨c, hc, hcT⟩ := hT n
    refine ⟨c, hc, hcT, fun hpre ↦ hp (fun i hi ↦ ?_)⟩
    rw [isSeqPrefixM_iff, mUnpair1_mPair hACA.1.1.1,
      mUnpair2_mPair hACA.1.1.1] at hpre
    exact (hpre.2 i hi).trans (hc.2 i (hi.trans_le hpre.1))

def cylinder (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) : WordTree M S r K where
  nodes := {q | q ∈ T.nodes ∧ NodeCompatible K p q}
  coded := ((ArithDefinable.mem T.coded (0 : Fin 1)).and
    (ArithDefinable.nodeCompatible hACA.1.1.1 (ArithFunction.const K)
      (ArithFunction.const p) (ArithFunction.var (0 : Fin 1)))).comprehension hACA
  valid := fun q hq ↦ T.valid q hq.1
  prefix_closed := fun q q' hq hq' hqq' ↦
    ⟨T.prefix_closed q q' hq hq'.1 hqq', fun i hip hiq ↦
      (hq'.2 i hip (hiq.trans_le hqq'.1)).trans (hqq'.2 i hiq).symm⟩

theorem hasPath_cylinder_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) (w : CodedWord M S r) :
    (T.cylinder hACA p).HasPath w ↔ T.HasPath w ∧ NodeAgrees K p w := by
  constructor
  · intro h
    refine ⟨fun n ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨c, hc, hcT, _⟩ := h n
      exact ⟨c, hc, hcT⟩
    · obtain ⟨c, hc, _, hcomp⟩ := h (mUnpair1 p)
      have hi' : i < mUnpair1 (mPair (mUnpair1 p) c) := by
        rwa [mUnpair1_mPair hACA.1.1.1]
      have heq := hcomp i hi hi'
      rw [mUnpair2_mPair hACA.1.1.1] at heq
      exact heq.trans (hc.2 i hi)
  · rintro ⟨hw, hp⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, fun i hip hiq ↦ ?_⟩
    rw [mUnpair1_mPair hACA.1.1.1] at hiq
    rw [mUnpair2_mPair hACA.1.1.1]
    exact (hp i hip).trans (hc.2 i hiq).symm

def Live {r K : M} (T : WordTree M S r K) (p : M) : Prop :=
  IsCodedSeqM r K p ∧ ∀ n : M, ∃ q ∈ T.nodes,
    n ≤ mUnpair1 q ∧ NodeCompatible K p q

theorem live_definable (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) {n : ℕ} {p : (Fin n → M) → M}
    (hp : ArithFunction S p) : ArithDefinable S (fun v ↦ T.Live (p v)) := by
  have hq : ArithFunction S (fun v : Fin (n + 2) → M ↦ v (Fin.last (n + 1))) :=
    ArithFunction.var _
  have hbound : ArithFunction S (fun v : Fin (n + 2) → M ↦ v (Fin.last n).castSucc) :=
    ArithFunction.var _
  have hp' := hp.reindex (fun i ↦ i.castSucc.castSucc)
  have hmem := hq.mem T.coded
  have hlen := hbound.le (ArithFunction.mUnpair1 hI0 hq)
  have hcomp := ArithDefinable.nodeCompatible hI0 (ArithFunction.const K) hp' hq
  have hvalid := ArithDefinable.codedSeq hI0
    (ArithFunction.const r) (ArithFunction.const K) hp
  exact (hvalid.and (hmem.and (hlen.and hcomp)).ex.all).congr (fun v ↦ by
    have hv (x y : M) :
        Fin.snoc (Fin.snoc v x) y ∘ (fun i ↦ i.castSucc.castSucc) = v := by
      ext i
      simp only [Function.comp_apply, Fin.snoc_castSucc]
    simp only [Live, Fin.snoc_castSucc, Fin.snoc_last, hv])

theorem live_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) :
    T.Live p ↔ IsCodedSeqM r K p ∧
      ∃ w : CodedWord M S r, T.HasPath w ∧ NodeAgrees K p w := by
  constructor
  · rintro ⟨hp, hU⟩
    have hUcyl : (T.cylinder hACA p).UnboundedLengths := by
      intro n
      obtain ⟨q, hq, hn, hc⟩ := hU n
      exact ⟨q, ⟨hq, hc⟩, hn⟩
    obtain ⟨w, hw⟩ := (T.cylinder hACA p).hasPath_of_unbounded hACA hUcyl
    exact ⟨hp, w, (T.hasPath_cylinder_iff hACA p w).mp hw⟩
  · rintro ⟨hp, w, hw, hwp⟩
    refine ⟨hp, fun n ↦ ?_⟩
    have hcyl := (T.hasPath_cylinder_iff hACA p w).mpr ⟨hw, hwp⟩
    obtain ⟨q, hq, hn⟩ := (T.cylinder hACA p).unbounded_of_hasPath hACA.1.1.1 hcyl n
    exact ⟨q, hq.1, hn, hq.2⟩

theorem exists_path_of_live (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {p : M} (hp : T.Live p) :
    ∃ w : CodedWord M S r, T.HasPath w ∧ NodeAgrees K p w :=
  ((T.live_iff hACA p).mp hp).2

theorem live_of_path (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {p : M} (hp : IsCodedSeqM r K p)
    {w : CodedWord M S r} (hw : T.HasPath w) (hwp : NodeAgrees K p w) : T.Live p :=
  (T.live_iff hACA p).mpr ⟨hp, w, hw, hwp⟩

theorem mem_of_live (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {p : M} (hp : T.Live p) : p ∈ T.nodes := by
  obtain ⟨w, hw, hwp⟩ := T.exists_path_of_live hACA hp
  exact T.mem_of_hasPath hACA.1.1.1 hw hp.1 hwp

end WordTree

structure WordTreeFamily (M : Type*) [ExpArith M] (S : Set (Set M)) (r K : M) where
  tree : M → WordTree M S r K
  coded : {q : M | mUnpair2 q ∈ (tree (mUnpair1 q)).nodes} ∈ S

instance {r K : M} : CoeFun (WordTreeFamily M S r K)
    (fun _ ↦ M → WordTree M S r K) := ⟨WordTreeFamily.tree⟩

namespace WordTreeFamily

def nodeCode {r K : M} (F : WordTreeFamily M S r K) : Set M :=
  {q : M | mUnpair2 q ∈ (F (mUnpair1 q)).nodes}

theorem pair_mem_nodeCode_iff (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (i p : M) :
    mPair i p ∈ F.nodeCode ↔ p ∈ (F i).nodes := by
  simp only [nodeCode, Set.mem_ofPred_eq, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

def Decreasing {r K : M} (F : WordTreeFamily M S r K) : Prop :=
  ∀ i j : M, i ≤ j → (F j).nodes ⊆ (F i).nodes

theorem member_definable (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : WordTreeFamily M S r K) {n : ℕ}
    {i p : (Fin n → M) → M} (hi : ArithFunction S i) (hp : ArithFunction S p) :
    ArithDefinable S (fun v ↦ p v ∈ (F (i v)).nodes) :=
  ((ArithFunction.mPair hI0 hi hp).mem F.coded).congr
    (fun v ↦ F.pair_mem_nodeCode_iff hI0 (i v) (p v))

def diagonal (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (hF : F.Decreasing) : WordTree M S r K where
  nodes := {p | p ∈ (F (mUnpair1 p)).nodes}
  coded := (F.member_definable hACA.1.1.1
    (ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1)))
    (ArithFunction.var (0 : Fin 1))).comprehension hACA
  valid := fun p hp ↦ (F (mUnpair1 p)).valid p hp
  prefix_closed := fun p q hp hq hpq ↦
    hF (mUnpair1 p) (mUnpair1 q) hpq.1
      ((F (mUnpair1 q)).prefix_closed p q hp hq hpq)

theorem diagonal_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (hF : F.Decreasing) (w : CodedWord M S r) :
    (F.diagonal hACA hF).HasPath w ↔ ∀ i : M, (F i).HasPath w := by
  constructor
  · intro h i n
    obtain ⟨c, hc, hcD⟩ := h n
    obtain ⟨d, hd, hdD⟩ := h (max i n)
    have hdT : mPair (max i n) d ∈ (F (max i n)).nodes := by
      simpa only [diagonal, Set.mem_ofPred_eq, mUnpair1_mPair hACA.1.1.1] using hdD
    refine ⟨c, hc, (F i).prefix_closed (mPair n c) (mPair (max i n) d)
      (hc.isCodedSeq hACA.1.1.1) (hF i (max i n) (le_max_left _ _) hdT) ?_⟩
    rw [isSeqPrefixM_iff, mUnpair1_mPair hACA.1.1.1, mUnpair1_mPair hACA.1.1.1,
      mUnpair2_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
    exact ⟨le_max_right _ _, fun j hj ↦ (hc.2 j hj).trans
      (hd.2 j (hj.trans_le (le_max_right _ _))).symm⟩
  · intro h n
    obtain ⟨c, hc, hcT⟩ := h n n
    refine ⟨c, hc, ?_⟩
    simpa only [diagonal, Set.mem_ofPred_eq, mUnpair1_mPair hACA.1.1.1] using hcT

theorem diagonal_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (hF : F.Decreasing)
    (hU : ∀ i : M, (F i).UnboundedLengths) : (F.diagonal hACA hF).UnboundedLengths := by
  intro n
  obtain ⟨w, hw⟩ := (F n).hasPath_of_unbounded hACA (hU n)
  obtain ⟨c, hc, hcT⟩ := hw n
  refine ⟨mPair n c, ?_, by rw [mUnpair1_mPair hACA.1.1.1]⟩
  simpa only [diagonal, Set.mem_ofPred_eq, mUnpair1_mPair hACA.1.1.1] using hcT

theorem exists_common_path (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (hF : F.Decreasing)
    (hU : ∀ i : M, (F i).UnboundedLengths) :
    ∃ w : CodedWord M S r, ∀ i : M, (F i).HasPath w := by
  obtain ⟨w, hw⟩ := (F.diagonal hACA hF).hasPath_of_unbounded hACA
    (F.diagonal_unbounded hACA hF hU)
  exact ⟨w, (F.diagonal_hasPath_iff hACA hF w).mp hw⟩

end WordTreeFamily

end BoundedHindman
