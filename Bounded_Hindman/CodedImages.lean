import Bounded_Hindman.ReindexDynamics
import Bounded_Hindman.TreeCompactness

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure CodedReindexMap (M : Type*) [ExpArith M] (S : Set (Set M)) where
  idx : M → M
  idx_arith : ArithFunction S (fun v : Fin 1 → M ↦ idx (v 0))
  bound : M → M
  bound_arith : ArithFunction S (fun v : Fin 1 → M ↦ bound (v 0))
  idx_lt_bound : ∀ L i : M, i < L → idx i < bound L

namespace CodedReindexMap

variable (P : CodedReindexMap M S)

theorem idx_comp_arith {n : ℕ} {f : (Fin n → M) → M}
    (hf : ArithFunction S f) : ArithFunction S (fun v ↦ P.idx (f v)) :=
  (P.idx_arith.comp (fun _ ↦ f) (fun _ ↦ hf)).congr (fun _ ↦ rfl)

theorem bound_comp_arith {n : ℕ} {f : (Fin n → M) → M}
    (hf : ArithFunction S f) : ArithFunction S (fun v ↦ P.bound (f v)) :=
  (P.bound_arith.comp (fun _ ↦ f) (fun _ ↦ hf)).congr (fun _ ↦ rfl)

noncomputable def act (hACA : ModelsACA0 M S) {r : M}
    (w : CodedWord M S r) : CodedWord M S r where
  val i := w (P.idx i)
  coded := by
    have hw := ArithFunction.of_isCodedFun hACA.1.1.1 w.coded
    exact ((hw.comp (fun _ ↦ fun v : Fin 1 → M ↦ P.idx (v 0))
      (fun _ ↦ P.idx_arith)).congr (fun _ ↦ rfl)).isCodedFun hACA
  bound i := w.bound (P.idx i)

@[simp] theorem act_apply (hACA : ModelsACA0 M S) {r : M}
    (w : CodedWord M S r) (i : M) : P.act hACA w i = w (P.idx i) := rfl

theorem act_agree (hACA : ModelsACA0 M S) {r L : M}
    {w v : CodedWord M S r} (h : WordAgree w v (P.bound L)) :
    WordAgree (P.act hACA w) (P.act hACA v) L :=
  fun i hi ↦ h (P.idx i) (P.idx_lt_bound L i hi)

def PreimageNode {r K : M} (T : WordTree M S r K) (p q : M) : Prop :=
  q ∈ T.nodes ∧ ∀ i < mUnpair1 p, P.idx i < mUnpair1 q →
    seqAt K (mUnpair2 q) (P.idx i) = seqAt K (mUnpair2 p) i

theorem preimageNode_prefix {r K p q q' : M} (T : WordTree M S r K)
    (hq' : IsCodedSeqM r K q') (hq : P.PreimageNode T p q)
    (hpre : IsSeqPrefixM K q' q) : P.PreimageNode T p q' := by
  refine ⟨T.prefix_closed q' q hq' hq.1 hpre, fun i hi hidx ↦ ?_⟩
  exact (hpre.2 (P.idx i) hidx).trans (hq.2 i hi (hidx.trans_le hpre.1))

theorem preimageNode_mono_pattern {r K p p' q : M} (T : WordTree M S r K)
    (hpre : IsSeqPrefixM K p p') (hq : P.PreimageNode T p' q) :
    P.PreimageNode T p q := by
  refine ⟨hq.1, fun i hi hidx ↦ ?_⟩
  exact (hq.2 i (hi.trans_le hpre.1) hidx).trans (hpre.2 i hi).symm

theorem preimageNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ P.PreimageNode T (v 0) (v 1)) := by
  have hplen : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 0)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 0)
  have hqlen : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hpcode : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair2 (v 0)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 0)
  have hqcode : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)
  have hidx : ArithFunction S (fun v : Fin 3 → M ↦ P.idx (v 2)) :=
    P.idx_comp_arith (ArithFunction.var 2)
  have hleft := ArithFunction.seqAt hI0 (ArithFunction.const K) hqcode hidx
  have hright := ArithFunction.seqAt hI0 (ArithFunction.const K) hpcode (ArithFunction.var 2)
  have hall := (((ArithFunction.var 2).lt hplen).imp
    ((hidx.lt hqlen).imp (hleft.eq hright))).all
  exact ((ArithDefinable.mem T.coded (1 : Fin 2)).and hall).congr (fun _ ↦ Iff.rfl)

noncomputable def preimageCylinder (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) : WordTree M S r K where
  nodes := {q | P.PreimageNode T p q}
  coded := by
    have h := (P.preimageNode_arith hACA.1.1.1 T).comp
      ![(fun _ : Fin 1 → M ↦ p), (fun v ↦ v 0)]
      (fun i ↦ by fin_cases i; exact ArithFunction.const p; exact ArithFunction.var 0)
    exact h.comprehension hACA
  valid q hq := T.valid q hq.1
  prefix_closed q' q hq' hq hpre := P.preimageNode_prefix T hq' hq hpre

theorem preimageCylinder_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) (w : CodedWord M S r) :
    (P.preimageCylinder hACA T p).HasPath w ↔
      T.HasPath w ∧ NodeAgrees K p (P.act hACA w) := by
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨c, hc, hcT⟩ := hw n
      exact ⟨c, hc, hcT.1⟩
    · obtain ⟨c, hc, hcT⟩ := hw (P.idx i + 1)
      have hidx : P.idx i < mUnpair1 (mPair (P.idx i + 1) c) := by
        rw [mUnpair1_mPair hACA.1.1.1]
        exact ExpArith.lt_add_one _
      have heq := hcT.2 i hi hidx
      rw [mUnpair2_mPair hACA.1.1.1] at heq
      exact heq.symm.trans (hc.2 (P.idx i) (ExpArith.lt_add_one _))
  · rintro ⟨hw, hmatch⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, fun i hi hidx ↦ ?_⟩
    have hidx' : P.idx i < n := by
      simpa only [mUnpair1_mPair hACA.1.1.1] using hidx
    rw [mUnpair2_mPair hACA.1.1.1]
    exact (hc.2 (P.idx i) hidx').trans (hmatch i hi).symm

theorem preimageCylinder_mono (hACA : ModelsACA0 M S) {r K p p' : M}
    (T : WordTree M S r K) (hpre : IsSeqPrefixM K p p') :
    (P.preimageCylinder hACA T p').nodes ⊆ (P.preimageCylinder hACA T p).nodes :=
  fun _ hq ↦ P.preimageNode_mono_pattern T hpre hq

def WindowPreimageNode {r K : M} (T : WordTree M S r K)
    (v : CodedWord M S r) (n q : M) : Prop :=
  q ∈ T.nodes ∧ ∀ i < n, P.idx i < mUnpair1 q →
    seqAt K (mUnpair2 q) (P.idx i) = v i

theorem windowPreimageNode_prefix {r K n q q' : M}
    (T : WordTree M S r K) (v : CodedWord M S r)
    (hq' : IsCodedSeqM r K q') (hq : P.WindowPreimageNode T v n q)
    (hpre : IsSeqPrefixM K q' q) : P.WindowPreimageNode T v n q' := by
  refine ⟨T.prefix_closed q' q hq' hq.1 hpre, fun i hi hidx ↦ ?_⟩
  exact (hpre.2 (P.idx i) hidx).trans (hq.2 i hi (hidx.trans_le hpre.1))

theorem windowPreimageNode_mono {r K n n' q : M}
    (T : WordTree M S r K) (v : CodedWord M S r) (hn : n ≤ n')
    (hq : P.WindowPreimageNode T v n' q) : P.WindowPreimageNode T v n q :=
  ⟨hq.1, fun i hi ↦ hq.2 i (hi.trans_le hn)⟩

theorem windowPreimageNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) :
    ArithDefinable S (fun v : Fin 2 → M ↦ P.WindowPreimageNode T w (v 0) (v 1)) := by
  have hqlen : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hqcode : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)
  have hidx : ArithFunction S (fun v : Fin 3 → M ↦ P.idx (v 2)) :=
    P.idx_comp_arith (ArithFunction.var 2)
  have hleft := ArithFunction.seqAt hI0 (ArithFunction.const K) hqcode hidx
  have hw := ArithFunction.of_isCodedFun hI0 w.coded
  have hright : ArithFunction S (fun v : Fin 3 → M ↦ w (v 2)) :=
    (hw.reindex (fun _ ↦ (2 : Fin 3))).congr (fun _ ↦ rfl)
  have hall := (((ArithFunction.var (2 : Fin 3)).lt (ArithFunction.var 0)).imp
    ((hidx.lt hqlen).imp (hleft.eq hright))).all
  exact ((ArithDefinable.mem T.coded (1 : Fin 2)).and hall).congr (fun _ ↦ Iff.rfl)

noncomputable def windowPreimage (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) (n : M) : WordTree M S r K where
  nodes := {q | P.WindowPreimageNode T w n q}
  coded := by
    have h := (P.windowPreimageNode_arith hACA.1.1.1 T w).comp
      ![(fun _ : Fin 1 → M ↦ n), (fun v ↦ v 0)]
      (fun i ↦ by fin_cases i; exact ArithFunction.const n; exact ArithFunction.var 0)
    exact h.comprehension hACA
  valid q hq := T.valid q hq.1
  prefix_closed q' q hq' hq hpre := P.windowPreimageNode_prefix T w hq' hq hpre

theorem windowPreimage_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (v w : CodedWord M S r) (n : M) :
    (P.windowPreimage hACA T v n).HasPath w ↔
      T.HasPath w ∧ WordAgree (P.act hACA w) v n := by
  constructor
  · intro hw
    refine ⟨fun L ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨c, hc, hcT⟩ := hw L
      exact ⟨c, hc, hcT.1⟩
    · obtain ⟨c, hc, hcT⟩ := hw (P.idx i + 1)
      have hidx : P.idx i < mUnpair1 (mPair (P.idx i + 1) c) := by
        rw [mUnpair1_mPair hACA.1.1.1]
        exact ExpArith.lt_add_one _
      have heq := hcT.2 i hi hidx
      rw [mUnpair2_mPair hACA.1.1.1] at heq
      exact (hc.2 (P.idx i) (ExpArith.lt_add_one _)).symm.trans heq
  · rintro ⟨hw, hagree⟩ L
    obtain ⟨c, hc, hcT⟩ := hw L
    refine ⟨c, hc, hcT, fun i hi hidx ↦ ?_⟩
    have hidx' : P.idx i < L := by
      simpa only [mUnpair1_mPair hACA.1.1.1] using hidx
    rw [mUnpair2_mPair hACA.1.1.1]
    exact (hc.2 (P.idx i) hidx').trans (hagree i hi)

noncomputable def windowPreimageFamily (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) : WordTreeFamily M S r K where
  tree n := P.windowPreimage hACA T w n
  coded := by
    have hfst : ArithFunction S (fun v : Fin 1 → M ↦ mUnpair1 (v 0)) :=
      ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var 0)
    have hsnd : ArithFunction S (fun v : Fin 1 → M ↦ mUnpair2 (v 0)) :=
      ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var 0)
    have h := (P.windowPreimageNode_arith hACA.1.1.1 T w).comp
      ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0)), (fun v ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact hfst; exact hsnd)
    exact h.comprehension hACA

theorem windowPreimageFamily_decreasing (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) :
    (P.windowPreimageFamily hACA T w).Decreasing :=
  fun _ _ hij _ hq ↦ P.windowPreimageNode_mono T w hij hq

def ImageNode {r K : M} (T : WordTree M S r K) (p : M) : Prop :=
  IsCodedSeqM r K p ∧ ∀ L : M, ∃ q : M, P.PreimageNode T p q ∧ L ≤ mUnpair1 q

theorem imageNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 1 → M ↦ P.ImageNode T (v 0)) := by
  have hvalid : ArithDefinable S (fun v : Fin 1 → M ↦ IsCodedSeqM r K (v 0)) :=
    ArithDefinable.codedSeq hI0 (ArithFunction.const r) (ArithFunction.const K)
      (ArithFunction.var 0)
  have hnode : ArithDefinable S (fun v : Fin 3 → M ↦ P.PreimageNode T (v 0) (v 2)) :=
    ((P.preimageNode_arith hI0 T).reindex ![0, 2]).congr (fun _ ↦ Iff.rfl)
  have hlen : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 2)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 2)
  exact (hvalid.and (hnode.and ((ArithFunction.var 1).le hlen)).ex.all).congr
    (fun _ ↦ Iff.rfl)

noncomputable def imageTree (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : WordTree M S r K where
  nodes := {p | P.ImageNode T p}
  coded := (P.imageNode_arith hACA.1.1.1 T).comprehension hACA
  valid _ hp := hp.1
  prefix_closed p q hp hq hpq := by
    refine ⟨hp, fun L ↦ ?_⟩
    obtain ⟨z, hz, hL⟩ := hq.2 L
    exact ⟨z, P.preimageNode_mono_pattern T hpq hz, hL⟩

theorem imageNode_iff_has_preimage (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) :
    P.ImageNode T p ↔ IsCodedSeqM r K p ∧
      ∃ w : CodedWord M S r, T.HasPath w ∧ NodeAgrees K p (P.act hACA w) := by
  constructor
  · rintro ⟨hp, hU⟩
    obtain ⟨w, hw⟩ := (P.preimageCylinder hACA T p).hasPath_of_unbounded hACA hU
    exact ⟨hp, w, (P.preimageCylinder_hasPath_iff hACA T p w).mp hw⟩
  · rintro ⟨hp, w, hw, hmatch⟩
    exact ⟨hp, (P.preimageCylinder hACA T p).unbounded_of_hasPath hACA.1.1.1
      ((P.preimageCylinder_hasPath_iff hACA T p w).mpr ⟨hw, hmatch⟩)⟩

theorem image_hasPath_of_map (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) {w : CodedWord M S r}
    (hw : T.HasPath w) : (P.imageTree hACA T).HasPath (P.act hACA w) := by
  intro n
  obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr (P.act hACA w) n
  refine ⟨c, hc, (P.imageNode_iff_has_preimage hACA T (mPair n c)).mpr ?_⟩
  exact ⟨hc.isCodedSeq hACA.1.1.1, w, hw,
    (nodeAgrees_pair_iff hACA.1.1.1 (P.act hACA w)).mpr hc.2⟩

theorem exists_preimage_of_image_hasPath (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {v : CodedWord M S r}
    (hv : (P.imageTree hACA T).HasPath v) :
    ∃ w : CodedWord M S r, T.HasPath w ∧ P.act hACA w = v := by
  have hU (n : M) : (P.windowPreimage hACA T v n).UnboundedLengths := by
    obtain ⟨c, hc, hcI⟩ := hv n
    obtain ⟨_, w, hw, hmatch⟩ := (P.imageNode_iff_has_preimage hACA T (mPair n c)).mp hcI
    have hmap := (nodeAgrees_pair_iff hACA.1.1.1 (P.act hACA w)).mp hmatch
    have hagree : WordAgree (P.act hACA w) v n :=
      fun i hi ↦ (hmap i hi).symm.trans (hc.2 i hi)
    exact (P.windowPreimage hACA T v n).unbounded_of_hasPath hACA.1.1.1
      ((P.windowPreimage_hasPath_iff hACA T v w n).mpr ⟨hw, hagree⟩)
  obtain ⟨w, hw⟩ := (P.windowPreimageFamily hACA T v).exists_common_path hACA
    (P.windowPreimageFamily_decreasing hACA T v) hU
  refine ⟨w, ((P.windowPreimage_hasPath_iff hACA T v w 0).mp (hw 0)).1, ?_⟩
  apply CodedWord.ext
  intro i
  exact ((P.windowPreimage_hasPath_iff hACA T v w (i + 1)).mp (hw (i + 1))).2
    i (ExpArith.lt_add_one i)

theorem image_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) (v : CodedWord M S r) :
    (P.imageTree hACA T).HasPath v ↔
      ∃ w : CodedWord M S r, T.HasPath w ∧ P.act hACA w = v := by
  constructor
  · exact P.exists_preimage_of_image_hasPath hACA T
  · rintro ⟨w, hw, rfl⟩
    exact P.image_hasPath_of_map hACA hr T hw

theorem image_unbounded_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) :
    (P.imageTree hACA T).UnboundedLengths ↔ T.UnboundedLengths := by
  constructor
  · intro hI
    obtain ⟨v, hv⟩ := (P.imageTree hACA T).hasPath_of_unbounded hACA hI
    obtain ⟨w, hw, _⟩ := P.exists_preimage_of_image_hasPath hACA T hv
    exact T.unbounded_of_hasPath hACA.1.1.1 hw
  · intro hT
    obtain ⟨w, hw⟩ := T.hasPath_of_unbounded hACA hT
    exact (P.imageTree hACA T).unbounded_of_hasPath hACA.1.1.1
      (P.image_hasPath_of_map hACA hr T hw)

def Semiconjugates (A B : ReindexAction M S) : Prop :=
  ∀ n i : M, A.idx n (P.idx i) = P.idx (B.idx n i)

theorem act_semiconjugates (hACA : ModelsACA0 M S)
    {A B : ReindexAction M S} (h : P.Semiconjugates A B) {r : M}
    (n : M) (w : CodedWord M S r) :
    P.act hACA (A.act hACA n w) = B.act hACA n (P.act hACA w) := by
  apply CodedWord.ext
  intro i
  exact congrArg w.val (h n i)

theorem image_forwardInvariant (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    {A B : ReindexAction M S} (hcomm : P.Semiconjugates A B)
    (hinv : T.ForwardInvariant hACA A) :
    (P.imageTree hACA T).ForwardInvariant hACA B := by
  intro v hv n
  obtain ⟨w, hw, rfl⟩ := P.exists_preimage_of_image_hasPath hACA T hv
  have hn := P.image_hasPath_of_map hACA hr T (hinv w hw n)
  simpa only [P.act_semiconjugates hACA hcomm] using hn

theorem image_denseOrbits (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {A B : ReindexAction M S}
    (hcomm : P.Semiconjugates A B) (hdense : T.DenseOrbits hACA A) :
    (P.imageTree hACA T).DenseOrbits hACA B := by
  intro u hu v hv L
  obtain ⟨w, hw, rfl⟩ := P.exists_preimage_of_image_hasPath hACA T hu
  obtain ⟨z, hz, rfl⟩ := P.exists_preimage_of_image_hasPath hACA T hv
  obtain ⟨n, hn⟩ := hdense w hw z hz (P.bound L)
  refine ⟨n, ?_⟩
  have hagree := P.act_agree hACA hn
  simpa only [P.act_semiconjugates hACA hcomm] using hagree

theorem image_uniform_returns (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) {A B : ReindexAction M S}
    (hcomm : P.Semiconjugates A B) (hreturns : T.UniformCylinderReturns hACA A) :
    (P.imageTree hACA T).UniformCylinderReturns hACA B := by
  intro p _ hmeet
  obtain ⟨v, hv, hmatch⟩ := hmeet
  obtain ⟨z, hz, rfl⟩ := P.exists_preimage_of_image_hasPath hACA T hv
  let L := P.bound (mUnpair1 p)
  obtain ⟨c, hc, _⟩ := hz L
  have hq : NodeAgrees K (mPair L c) z :=
    (nodeAgrees_pair_iff hACA.1.1.1 z).mpr hc.2
  obtain ⟨R, hRpos, hR⟩ := hreturns (mPair L c) (hc.isCodedSeq hACA.1.1.1) ⟨z, hz, hq⟩
  refine ⟨R, hRpos, fun u hu C ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := P.exists_preimage_of_image_hasPath hACA T hu
  obtain ⟨n, hCn, hnC, hhit⟩ := hR w hw C
  have hhit' := (nodeAgrees_pair_iff hACA.1.1.1 (A.act hACA n w)).mp hhit
  have hinput : WordAgree (A.act hACA n w) z (P.bound (mUnpair1 p)) :=
    fun i hi ↦ (hhit' i hi).symm.trans (hc.2 i hi)
  have houtput : WordAgree (B.act hACA n (P.act hACA w)) (P.act hACA z) (mUnpair1 p) := by
    simpa only [P.act_semiconjugates hACA hcomm] using P.act_agree hACA hinput
  exact ⟨n, hCn, hnC, fun i hi ↦ (hmatch i hi).trans (houtput i hi).symm⟩

theorem image_onto (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    {A B : ReindexAction M S} (hcomm : P.Semiconjugates A B)
    (honto : ∀ w : CodedWord M S r, T.HasPath w →
      ∃ z : CodedWord M S r, T.HasPath z ∧ A.act hACA 1 z = w) :
    ∀ v : CodedWord M S r, (P.imageTree hACA T).HasPath v →
      ∃ u : CodedWord M S r, (P.imageTree hACA T).HasPath u ∧ B.act hACA 1 u = v := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := P.exists_preimage_of_image_hasPath hACA T hv
  obtain ⟨z, hz, hzw⟩ := honto w hw
  refine ⟨P.act hACA z, P.image_hasPath_of_map hACA hr T hz, ?_⟩
  rw [← P.act_semiconjugates hACA hcomm, hzw]

end CodedReindexMap

def ReindexAction.atTime (A : ReindexAction M S) (n : M) : CodedReindexMap M S where
  idx i := A.idx n i
  idx_arith := A.idx_comp_arith (ArithFunction.const n) (ArithFunction.var 0)
  bound L := A.bound n L
  bound_arith := A.bound_comp_arith (ArithFunction.const n) (ArithFunction.var 0)
  idx_lt_bound L i hi := A.idx_lt_bound n L i hi

@[simp] theorem ReindexAction.atTime_act (A : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r : M} (n : M) (w : CodedWord M S r) :
    (A.atTime n).act hACA w = A.act hACA n w := CodedWord.ext (fun _ ↦ rfl)

end BoundedHindman
