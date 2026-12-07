import Bounded_Hindman.CodedWords

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

@[ext] theorem CodedWord.ext {r : M} {w v : CodedWord M S r}
    (h : ∀ i : M, w i = v i) : w = v := by
  cases w with
  | mk w hw hr =>
    cases v with
    | mk v hv hs =>
      have heq : w = v := funext h
      cases heq
      rfl

structure ReindexAction (M : Type*) [ExpArith M] (S : Set (Set M)) where
  idx : M → M → M
  idx_arith : ArithFunction S (fun v : Fin 2 → M ↦ idx (v 0) (v 1))
  idx_zero : ∀ i : M, idx 0 i = i
  idx_add : ∀ n m i : M, idx (n + m) i = idx m (idx n i)
  bound : M → M → M
  bound_arith : ArithFunction S (fun v : Fin 2 → M ↦ bound (v 0) (v 1))
  idx_lt_bound : ∀ n L i : M, i < L → idx n i < bound n L

namespace ReindexAction

variable (A : ReindexAction M S)

theorem idx_comp_arith {n : ℕ} {f g : (Fin n → M) → M}
    (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithFunction S (fun v ↦ A.idx (f v) (g v)) :=
  (A.idx_arith.comp ![f, g] (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

theorem bound_comp_arith {n : ℕ} {f g : (Fin n → M) → M}
    (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithFunction S (fun v ↦ A.bound (f v) (g v)) :=
  (A.bound_arith.comp ![f, g] (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

noncomputable def act (hACA : ModelsACA0 M S) {r : M}
    (n : M) (w : CodedWord M S r) : CodedWord M S r where
  val i := w (A.idx n i)
  coded := by
    have hi : ArithFunction S (fun v : Fin 1 → M ↦ A.idx n (v 0)) :=
      A.idx_comp_arith (ArithFunction.const n) (ArithFunction.var 0)
    have hw := ArithFunction.of_isCodedFun hACA.1.1.1 w.coded
    exact ((hw.comp (fun _ ↦ fun v : Fin 1 → M ↦ A.idx n (v 0))
      (fun _ ↦ hi)).congr (fun _ ↦ rfl)).isCodedFun hACA
  bound i := w.bound (A.idx n i)

@[simp] theorem act_apply (hACA : ModelsACA0 M S) {r : M}
    (n : M) (w : CodedWord M S r) (i : M) :
    A.act hACA n w i = w (A.idx n i) := rfl

theorem act_zero_apply (hACA : ModelsACA0 M S) {r : M}
    (w : CodedWord M S r) (i : M) : A.act hACA 0 w i = w i := by
  simp only [act_apply, A.idx_zero]

theorem act_add_apply (hACA : ModelsACA0 M S) {r : M}
    (n m : M) (w : CodedWord M S r) (i : M) :
    A.act hACA (n + m) w i = A.act hACA n (A.act hACA m w) i := by
  simp only [act_apply, A.idx_add]

@[simp] theorem act_zero (hACA : ModelsACA0 M S) {r : M}
    (w : CodedWord M S r) : A.act hACA 0 w = w :=
  CodedWord.ext (A.act_zero_apply hACA w)

theorem act_add (hACA : ModelsACA0 M S) {r : M}
    (n m : M) (w : CodedWord M S r) :
    A.act hACA (n + m) w = A.act hACA n (A.act hACA m w) :=
  CodedWord.ext (A.act_add_apply hACA n m w)

theorem act_agree (hACA : ModelsACA0 M S) {r : M}
    {w v : CodedWord M S r} (n L : M)
    (h : WordAgree w v (A.bound n L)) :
    WordAgree (A.act hACA n w) (A.act hACA n v) L :=
  fun i hi ↦ h (A.idx n i) (A.idx_lt_bound n L i hi)

def FiniteHit (K q p t : M) : Prop :=
  ∀ i < mUnpair1 p,
    seqAt K (mUnpair2 q) (A.idx t i) = seqAt K (mUnpair2 p) i

theorem finiteHit_iff_nodeAgrees (hACA : ModelsACA0 M S) {r K q p t : M}
    {w : CodedWord M S r} (hq : NodeAgrees K q w)
    (hb : A.bound t (mUnpair1 p) ≤ mUnpair1 q) :
    A.FiniteHit K q p t ↔ NodeAgrees K p (A.act hACA t w) := by
  constructor
  · intro h i hi
    exact (h i hi).symm.trans
      (hq (A.idx t i) ((A.idx_lt_bound t _ i hi).trans_le hb))
  · intro h i hi
    exact (hq (A.idx t i) ((A.idx_lt_bound t _ i hi).trans_le hb)).trans
      (h i hi).symm

def AvoidNode {r K : M} (T : WordTree M S r K) (s e q : M) : Prop :=
  q ∈ T.nodes ∧ ∀ p < s, seqAt 1 e p = 1 →
    ∀ t ≤ mUnpair1 q, A.bound t (mUnpair1 p) ≤ mUnpair1 q →
      ¬ A.FiniteHit K q p t

theorem avoidNode_prefix {r K s e p q : M}
    (T : WordTree M S r K) (hp : IsCodedSeqM r K p)
    (hq : A.AvoidNode T s e q) (hpq : IsSeqPrefixM K p q) :
    A.AvoidNode T s e p := by
  refine ⟨T.prefix_closed p q hp hq.1 hpq, ?_⟩
  have hpre := isSeqPrefixM_iff.mp hpq
  intro z hz hbit t ht hb hhit
  apply hq.2 z hz hbit t (ht.trans hpre.1) (hb.trans hpre.1)
  intro i hi
  exact (hpre.2 (A.idx t i) ((A.idx_lt_bound t _ i hi).trans_le hb)).symm.trans
    (hhit i hi)

theorem finiteHit_arith (hI0 : ModelsISigma 0 M S) (K : M) :
    ArithDefinable S (fun v : Fin 3 → M ↦ A.FiniteHit K (v 0) (v 1) (v 2)) := by
  have hq : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair2 (v 0)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 0)
  have hp : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)
  have hlen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hidx : ArithFunction S (fun v : Fin 4 → M ↦ A.idx (v 2) (v 3)) :=
    A.idx_comp_arith (ArithFunction.var 2) (ArithFunction.var 3)
  have hleft := ArithFunction.seqAt hI0 (ArithFunction.const K) hq hidx
  have hright := ArithFunction.seqAt hI0 (ArithFunction.const K) hp (ArithFunction.var 3)
  exact (((ArithFunction.var 3).lt hlen).imp (hleft.eq hright)).all.congr (fun _ ↦ Iff.rfl)

theorem avoidNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 3 → M ↦ A.AvoidNode T (v 0) (v 1) (v 2)) := by
  have hlenq : ArithFunction S (fun v : Fin 5 → M ↦ mUnpair1 (v 2)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 2)
  have hlenp : ArithFunction S (fun v : Fin 5 → M ↦ mUnpair1 (v 3)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 3)
  have hbound : ArithFunction S (fun v : Fin 5 → M ↦ A.bound (v 4) (mUnpair1 (v 3))) :=
    A.bound_comp_arith (ArithFunction.var 4) hlenp
  have hhit : ArithDefinable S (fun v : Fin 5 → M ↦ A.FiniteHit K (v 2) (v 3) (v 4)) :=
    ((A.finiteHit_arith hI0 K).reindex ![2, 3, 4]).congr (fun _ ↦ Iff.rfl)
  have hallt := (((ArithFunction.var 4).le hlenq).imp
    ((hbound.le hlenq).imp hhit.not)).all
  have hbit : ArithFunction S (fun v : Fin 4 → M ↦ seqAt 1 (v 1) (v 3)) :=
    ArithFunction.seqAt hI0 (ArithFunction.const 1)
      (ArithFunction.var 1) (ArithFunction.var 3)
  have hallp := (((ArithFunction.var (3 : Fin 4)).lt (ArithFunction.var 0)).imp
    ((hbit.eq (ArithFunction.const 1)).imp hallt)).all
  exact ((ArithDefinable.mem T.coded (2 : Fin 3)).and hallp).congr (fun _ ↦ Iff.rfl)

noncomputable def avoidTree (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (s e : M) : WordTree M S r K where
  nodes := {q | A.AvoidNode T s e q}
  coded := by
    let fs : Fin 3 → (Fin 1 → M) → M := ![(fun _ ↦ s), (fun _ ↦ e), (fun v ↦ v 0)]
    have hfs : ∀ i, ArithFunction S (fs i) := by
      intro i
      fin_cases i
      · exact ArithFunction.const s
      · exact ArithFunction.const e
      · exact ArithFunction.var 0
    have h := (A.avoidNode_arith hACA.1.1.1 T).comp fs hfs
    exact h.comprehension hACA
  valid q hq := T.valid q hq.1
  prefix_closed p q hp hq hpq := A.avoidNode_prefix T hp hq hpq

theorem avoidTree_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (s e : M) (w : CodedWord M S r) :
    (A.avoidTree hACA T s e).HasPath w ↔ T.HasPath w ∧
      ∀ p < s, seqAt 1 e p = 1 → ∀ t : M, ¬ NodeAgrees K p (A.act hACA t w) := by
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, ?_⟩
    · obtain ⟨c, hc, hcT⟩ := hw n
      exact ⟨c, hc, hcT.1⟩
    · intro p hp hbit t hmatch
      let N := max t (A.bound t (mUnpair1 p))
      obtain ⟨c, hc, hcT⟩ := hw N
      have hn : NodeAgrees K (mPair N c) w :=
        (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
      have ht : t ≤ mUnpair1 (mPair N c) := by
        rw [mUnpair1_mPair hACA.1.1.1]
        exact le_max_left _ _
      have hb : A.bound t (mUnpair1 p) ≤ mUnpair1 (mPair N c) := by
        rw [mUnpair1_mPair hACA.1.1.1]
        exact le_max_right _ _
      exact hcT.2 p hp hbit t ht hb ((A.finiteHit_iff_nodeAgrees hACA hn hb).mpr hmatch)
  · rintro ⟨hw, havoid⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, ?_⟩
    intro p hp hbit t _ hb hhit
    have hn : NodeAgrees K (mPair n c) w :=
      (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
    exact havoid p hp hbit t ((A.finiteHit_iff_nodeAgrees hACA hn hb).mp hhit)

theorem avoidNode_mono_mask {r K s e s' e' q : M}
    (T : WordTree M S r K)
    (hmask : ∀ p < s, seqAt 1 e p = 1 → p < s' ∧ seqAt 1 e' p = 1)
    (hq : A.AvoidNode T s' e' q) : A.AvoidNode T s e q := by
  refine ⟨hq.1, fun p hp hbit ↦ ?_⟩
  obtain ⟨hp', hbit'⟩ := hmask p hp hbit
  exact hq.2 p hp' hbit'

def oneSidedShift : ReindexAction M S where
  idx n i := n + i
  idx_arith := (ArithFunction.var 0).add (ArithFunction.var 1)
  idx_zero i := zero_add i
  idx_add n m i := by ac_rfl
  bound n L := n + L
  bound_arith := (ArithFunction.var 0).add (ArithFunction.var 1)
  idx_lt_bound n L i hi := by simpa only [add_comm] using add_lt_add_left hi n

end ReindexAction

def WordTree.ForwardInvariant (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (A : ReindexAction M S) : Prop :=
  ∀ w : CodedWord M S r, T.HasPath w → ∀ n : M, T.HasPath (A.act hACA n w)

theorem ReindexAction.avoidTree_invariant (A : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r K : M} (T : WordTree M S r K)
    (hT : T.ForwardInvariant hACA A) (s e : M) :
    (A.avoidTree hACA T s e).ForwardInvariant hACA A := by
  intro w hw n
  obtain ⟨hwT, havoid⟩ := (A.avoidTree_hasPath_iff hACA T s e w).mp hw
  apply (A.avoidTree_hasPath_iff hACA T s e (A.act hACA n w)).mpr
  refine ⟨hT w hwT n, ?_⟩
  intro p hp hbit t hmatch
  apply havoid p hp hbit (t + n)
  intro i hi
  exact (hmatch i hi).trans (A.act_add_apply hACA t n w i).symm

def WordTree.UniformCylinderReturns (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (A : ReindexAction M S) : Prop :=
  ∀ p : M, IsCodedSeqM r K p →
    (∃ v : CodedWord M S r, T.HasPath v ∧ NodeAgrees K p v) →
    ∃ R : M, 0 < R ∧ ∀ w : CodedWord M S r, T.HasPath w → ∀ B : M,
      ∃ n : M, B < n ∧ n ≤ B + R ∧ NodeAgrees K p (A.act hACA n w)

def WordTree.DenseOrbits (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (A : ReindexAction M S) : Prop :=
  ∀ w : CodedWord M S r, T.HasPath w →
    ∀ v : CodedWord M S r, T.HasPath v → ∀ L : M,
      ∃ n : M, WordAgree (A.act hACA n w) v L

theorem WordTree.UniformCylinderReturns.denseOrbits (hACA : ModelsACA0 M S)
    {r K : M} (hr : r ≤ exp2 K) (T : WordTree M S r K) (A : ReindexAction M S)
    (h : T.UniformCylinderReturns hACA A) : T.DenseOrbits hACA A := by
  intro w hw v hv L
  obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr v L
  have hmatch : NodeAgrees K (mPair L c) v :=
    (nodeAgrees_pair_iff hACA.1.1.1 v).mpr hc.2
  obtain ⟨R, _, hR⟩ := h (mPair L c) (hc.isCodedSeq hACA.1.1.1) ⟨v, hv, hmatch⟩
  obtain ⟨n, _, _, hn⟩ := hR w hw 0
  refine ⟨n, fun i hi ↦ ?_⟩
  have hn' := (nodeAgrees_pair_iff hACA.1.1.1 (A.act hACA n w)).mp hn
  exact (hn' i hi).symm.trans (hc.2 i hi)

end BoundedHindman
