import Bounded_Hindman.ReindexDynamics
import Bounded_Hindman.TreeCompactness
import Bounded_Hindman.ArithRecursion

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace ReindexAction

variable (A : ReindexAction M S)

def AvoidNonempty {r K : M} (T : WordTree M S r K) (s e : M) : Prop :=
  ∀ L : M, ∃ q : M, A.AvoidNode T s e q ∧ L ≤ mUnpair1 q

theorem avoidNonempty_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ A.AvoidNonempty T (v 0) (v 1)) := by
  have hnode : ArithDefinable S (fun v : Fin 4 → M ↦ A.AvoidNode T (v 0) (v 1) (v 3)) :=
    ((A.avoidNode_arith hI0 T).reindex ![0, 1, 3]).congr (fun _ ↦ Iff.rfl)
  have hlen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 3)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 3)
  exact (hnode.and ((ArithFunction.var 2).le hlen)).ex.all.congr (fun _ ↦ Iff.rfl)

theorem avoidNonempty_iff_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (s e : M) :
    A.AvoidNonempty T s e ↔ (A.avoidTree hACA T s e).UnboundedLengths := Iff.rfl

theorem mask_append_one (hI0 : ModelsISigma 0 M S) {s e : M}
    (he : e < exp2 s) :
    e + exp2 s < exp2 (s + 1) ∧ seqAt 1 (e + exp2 s) s = 1 ∧
      ∀ p < s, seqAt 1 (e + exp2 s) p = seqAt 1 e p := by
  have he' : e < exp2 (1 * s) := by simpa only [one_mul] using he
  have hval : (1 : M) < exp2 1 := by
    rw [exp2_one]
    simpa only [one_add_one_eq_two] using ExpArith.lt_add_one (1 : M)
  simpa only [one_mul, mul_one] using seqAt_append hI0 he' hval

theorem mask_append_zero (hI0 : ModelsISigma 0 M S) {s e : M}
    (he : e < exp2 s) : e < exp2 (s + 1) ∧ seqAt 1 e s = 0 := by
  have he' : e < exp2 (1 * s) := by simpa only [one_mul] using he
  have hval : (0 : M) < exp2 1 := exp2_pos 1
  have h := seqAt_append hI0 he' hval
  constructor
  · simpa only [one_mul, mul_zero, add_zero] using h.1
  · simpa only [one_mul, mul_zero, add_zero] using h.2.1

theorem avoidNode_append_one_iff (hI0 : ModelsISigma 0 M S) {r K s e q : M}
    (T : WordTree M S r K) (he : e < exp2 s) :
    A.AvoidNode T (s + 1) (e + exp2 s) q ↔ A.AvoidNode T s e q ∧
      ∀ t ≤ mUnpair1 q, A.bound t (mUnpair1 s) ≤ mUnpair1 q →
        ¬ A.FiniteHit K q s t := by
  obtain ⟨_, hnew, hold⟩ := mask_append_one hI0 he
  constructor
  · intro h
    refine ⟨⟨h.1, fun p hp hbit ↦ ?_⟩, ?_⟩
    · exact h.2 p (hp.trans (ExpArith.lt_add_one s)) ((hold p hp).trans hbit)
    · exact h.2 s (ExpArith.lt_add_one s) hnew
  · rintro ⟨h, hnewhit⟩
    refine ⟨h.1, fun p hp hbit ↦ ?_⟩
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hp) with hps | rfl
    · exact h.2 p hps ((hold p hps).symm.trans hbit)
    · exact hnewhit

theorem avoidNode_append_zero_iff (hI0 : ModelsISigma 0 M S) {r K s e q : M}
    (T : WordTree M S r K) (he : e < exp2 s) :
    A.AvoidNode T (s + 1) e q ↔ A.AvoidNode T s e q := by
  have hz := (mask_append_zero hI0 he).2
  constructor
  · intro h
    exact ⟨h.1, fun p hp hbit ↦ h.2 p (hp.trans (ExpArith.lt_add_one s)) hbit⟩
  · intro h
    refine ⟨h.1, fun p hp hbit ↦ ?_⟩
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hp) with hps | rfl
    · exact h.2 p hps hbit
    · exact (zero_ne_one (hz.symm.trans hbit)).elim

theorem avoidNonempty_append_zero_iff (hI0 : ModelsISigma 0 M S) {r K s e : M}
    (T : WordTree M S r K) (he : e < exp2 s) :
    A.AvoidNonempty T (s + 1) e ↔ A.AvoidNonempty T s e := by
  constructor <;> intro h L
  · obtain ⟨q, hq, hL⟩ := h L
    exact ⟨q, (A.avoidNode_append_zero_iff hI0 T he).mp hq, hL⟩
  · obtain ⟨q, hq, hL⟩ := h L
    exact ⟨q, (A.avoidNode_append_zero_iff hI0 T he).mpr hq, hL⟩

noncomputable def nextMask {r K : M} (T : WordTree M S r K) (s e : M) : M := by
  classical
  exact if A.AvoidNonempty T (s + 1) (e + exp2 s) then e + exp2 s else e

theorem nextMask_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithFunction S (fun v : Fin 2 → M ↦ A.nextMask T (v 0) (v 1)) := by
  classical
  have hsucc : ArithFunction S (fun v : Fin 2 → M ↦ v 0 + 1) :=
    (ArithFunction.var 0).add (ArithFunction.const 1)
  have happ : ArithFunction S (fun v : Fin 2 → M ↦ v 1 + exp2 (v 0)) :=
    (ArithFunction.var 1).add ((ArithFunction.var 0).exp2)
  have hcond := (A.avoidNonempty_arith hI0 T).comp
    ![(fun v : Fin 2 → M ↦ v 0 + 1), (fun v ↦ v 1 + exp2 (v 0))]
    (fun i ↦ by fin_cases i; exact hsucc; exact happ)
  exact (ArithFunction.ite hcond happ (ArithFunction.var 1)).congr (fun _ ↦ rfl)

theorem nextMask_preserves (hI0 : ModelsISigma 0 M S) {r K s e : M}
    (T : WordTree M S r K) (he : e < exp2 s) (hT : A.AvoidNonempty T s e) :
    A.nextMask T s e < exp2 (s + 1) ∧
      A.AvoidNonempty T (s + 1) (A.nextMask T s e) ∧
      ∀ p < s, seqAt 1 (A.nextMask T s e) p = seqAt 1 e p := by
  classical
  by_cases h : A.AvoidNonempty T (s + 1) (e + exp2 s)
  · rw [nextMask, ite_eq_left h]
    obtain ⟨he', _, hold⟩ := mask_append_one hI0 he
    exact ⟨he', h, hold⟩
  · rw [nextMask, ite_eq_right h]
    exact ⟨(mask_append_zero hI0 he).1,
      (A.avoidNonempty_append_zero_iff hI0 T he).mpr hT, fun _ _ ↦ rfl⟩

noncomputable def masks (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : M → M :=
  Classical.choose (exists_arith_recursion hACA (A.nextMask T)
    (A.nextMask_arith hACA.1.1.1 T) 0)

theorem masks_spec (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) :
    IsCodedFun M S (A.masks hACA T) ∧ A.masks hACA T 0 = 0 ∧
      ∀ n : M, A.masks hACA T (n + 1) = A.nextMask T n (A.masks hACA T n) :=
  Classical.choose_spec (exists_arith_recursion hACA (A.nextMask T)
    (A.nextMask_arith hACA.1.1.1 T) 0)

theorem masks_coded (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : IsCodedFun M S (A.masks hACA T) :=
  (A.masks_spec hACA T).1

@[simp] theorem masks_zero (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : A.masks hACA T 0 = 0 := (A.masks_spec hACA T).2.1

theorem masks_succ (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (n : M) :
    A.masks hACA T (n + 1) = A.nextMask T n (A.masks hACA T n) :=
  (A.masks_spec hACA T).2.2 n

theorem masks_invariant (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) (n : M) :
    A.masks hACA T n < exp2 n ∧ A.AvoidNonempty T n (A.masks hACA T n) := by
  have hm : ArithFunction S (fun v : Fin 1 → M ↦ A.masks hACA T (v 0)) :=
    ArithFunction.of_isCodedFun hACA.1.1.1 (A.masks_coded hACA T)
  have hne := (A.avoidNonempty_arith hACA.1.1.1 T).comp
    ![(fun v : Fin 1 → M ↦ v 0), (fun v ↦ A.masks hACA T (v 0))]
    (fun i ↦ by fin_cases i; exact ArithFunction.var 0; exact hm)
  have hdef : ArithDefinable S (fun v : Fin 1 → M ↦
      A.masks hACA T (v 0) < exp2 (v 0) ∧
        A.AvoidNonempty T (v 0) (A.masks hACA T (v 0))) :=
    (hm.lt ((ArithFunction.var 0).exp2)).and hne
  have hbase : A.masks hACA T 0 < exp2 0 ∧
      A.AvoidNonempty T 0 (A.masks hACA T 0) := by
    rw [masks_zero, exp2_zero]
    refine ⟨zero_lt_one, fun L ↦ ?_⟩
    obtain ⟨q, hq, hL⟩ := hT L
    exact ⟨q, ⟨hq, fun p hp ↦ (not_lt_of_ge zero_le hp).elim⟩, hL⟩
  exact hdef.induction hACA hbase (fun s hs ↦ by
    simp only [Matrix.cons_val_zero] at hs ⊢
    rw [masks_succ]
    exact (A.nextMask_preserves hACA.1.1.1 T hs.1 hs.2).imp_right And.left) n

theorem masks_bit_offset (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (i p : M) (hp : p < i) (t : M) :
    seqAt 1 (A.masks hACA T (i + t)) p = seqAt 1 (A.masks hACA T i) p := by
  have hm : ArithFunction S (fun v : Fin 1 → M ↦ A.masks hACA T (v 0)) :=
    ArithFunction.of_isCodedFun hACA.1.1.1 (A.masks_coded hACA T)
  have hi : ArithFunction S (fun v : Fin 1 → M ↦ i + v 0) :=
    (ArithFunction.const i).add (ArithFunction.var 0)
  have hmi := hm.comp (fun _ ↦ fun v : Fin 1 → M ↦ i + v 0) (fun _ ↦ hi)
  have hleft := ArithFunction.seqAt hACA.1.1.1 (ArithFunction.const 1) hmi
    (ArithFunction.const p)
  have hdef : ArithDefinable S (fun v : Fin 1 → M ↦
      seqAt 1 (A.masks hACA T (i + v 0)) p = seqAt 1 (A.masks hACA T i) p) :=
    hleft.eq (ArithFunction.const _)
  apply hdef.induction hACA (by simp) (fun s hs ↦ ?_) t
  simp only [Matrix.cons_val_zero] at hs ⊢
  have hinv := A.masks_invariant hACA T hT (i + s)
  have hrec : A.masks hACA T (i + (s + 1)) =
      A.nextMask T (i + s) (A.masks hACA T (i + s)) := by
    rw [← add_assoc, masks_succ]
  rw [hrec]
  exact ((A.nextMask_preserves hACA.1.1.1 T hinv.1 hinv.2).2.2 p
    (hp.trans_le le_self_add)).trans hs

theorem masks_bit_persistent (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    {i j p : M} (hij : i ≤ j) (hp : p < i) :
    seqAt 1 (A.masks hACA T j) p = seqAt 1 (A.masks hACA T i) p := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hij
  exact A.masks_bit_offset hACA T hT i p hp t

noncomputable def avoidingFamily (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) : WordTreeFamily M S r K where
  tree n := A.avoidTree hACA T n (A.masks hACA T n)
  coded := by
    have hfst : ArithFunction S (fun v : Fin 1 → M ↦ mUnpair1 (v 0)) :=
      ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var 0)
    have hsnd : ArithFunction S (fun v : Fin 1 → M ↦ mUnpair2 (v 0)) :=
      ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var 0)
    have hm := ArithFunction.of_isCodedFun hACA.1.1.1 (A.masks_coded hACA T)
    have hmfst := hm.comp (fun _ ↦ fun v : Fin 1 → M ↦ mUnpair1 (v 0)) (fun _ ↦ hfst)
    let fs : Fin 3 → (Fin 1 → M) → M :=
      ![(fun v ↦ mUnpair1 (v 0)), (fun v ↦ A.masks hACA T (mUnpair1 (v 0))),
        (fun v ↦ mUnpair2 (v 0))]
    have hfs : ∀ i, ArithFunction S (fs i) := by
      intro i
      fin_cases i
      · exact hfst
      · exact hmfst
      · exact hsnd
    exact ((A.avoidNode_arith hACA.1.1.1 T).comp fs hfs).comprehension hACA

theorem avoidingFamily_decreasing (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) :
    (A.avoidingFamily hACA T).Decreasing := by
  intro i j hij q hq
  apply A.avoidNode_mono_mask T ?_ hq
  intro p hp hbit
  exact ⟨hp.trans_le hij, (A.masks_bit_persistent hACA T hT hij hp).trans hbit⟩

noncomputable def minimalTree (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) : WordTree M S r K :=
  (A.avoidingFamily hACA T).diagonal hACA (A.avoidingFamily_decreasing hACA T hT)

theorem minimalTree_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) (w : CodedWord M S r) :
    (A.minimalTree hACA T hT).HasPath w ↔
      ∀ i : M, (A.avoidTree hACA T i (A.masks hACA T i)).HasPath w :=
  (A.avoidingFamily hACA T).diagonal_hasPath_iff hACA
    (A.avoidingFamily_decreasing hACA T hT) w

theorem minimalTree_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) :
    (A.minimalTree hACA T hT).UnboundedLengths :=
  (A.avoidingFamily hACA T).diagonal_unbounded hACA
    (A.avoidingFamily_decreasing hACA T hT)
    (fun i ↦ (A.masks_invariant hACA T hT i).2)

theorem minimalTree_path_inclusion (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) {w : CodedWord M S r}
    (hw : (A.minimalTree hACA T hT).HasPath w) : T.HasPath w :=
  ((A.avoidTree_hasPath_iff hACA T 0 (A.masks hACA T 0) w).mp
    ((A.minimalTree_hasPath_iff hACA T hT w).mp hw 0)).1

theorem minimalTree_invariant (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA A) :
    (A.minimalTree hACA T hT).ForwardInvariant hACA A := by
  intro w hw n
  apply (A.minimalTree_hasPath_iff hACA T hT (A.act hACA n w)).mpr
  intro i
  exact (A.avoidTree_invariant hACA T hinv i (A.masks hACA T i)) w
    ((A.minimalTree_hasPath_iff hACA T hT w).mp hw i) n

theorem meeting_cylinder_rejected (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) (p : M)
    (hmeet : ∃ v : CodedWord M S r,
      (A.minimalTree hACA T hT).HasPath v ∧ NodeAgrees K p v) :
    ¬ A.AvoidNonempty T (p + 1) (A.masks hACA T p + exp2 p) := by
  classical
  intro hadd
  obtain ⟨v, hv, hmatch⟩ := hmeet
  have heq : A.masks hACA T (p + 1) = A.masks hACA T p + exp2 p := by
    rw [masks_succ, nextMask, ite_eq_left hadd]
  have hbit : seqAt 1 (A.masks hACA T (p + 1)) p = 1 := by
    rw [heq]
    exact (mask_append_one hACA.1.1.1 (A.masks_invariant hACA T hT p).1).2.1
  have hstage := (A.minimalTree_hasPath_iff hACA T hT v).mp hv (p + 1)
  have havoid := ((A.avoidTree_hasPath_iff hACA T (p + 1)
    (A.masks hACA T (p + 1)) v).mp hstage).2 p (ExpArith.lt_add_one p) hbit 0
  exact havoid (by simpa only [act_zero] using hmatch)

theorem first_hit_bound (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) (p : M)
    (hmeet : ∃ v : CodedWord M S r,
      (A.minimalTree hACA T hT).HasPath v ∧ NodeAgrees K p v) :
    ∃ D : M, ∀ w : CodedWord M S r, (A.minimalTree hACA T hT).HasPath w →
      ∃ t : M, t ≤ D ∧ NodeAgrees K p (A.act hACA t w) := by
  classical
  have hrej := A.meeting_cylinder_rejected hACA T hT p hmeet
  change ¬ ∀ L : M, ∃ q : M,
    A.AvoidNode T (p + 1) (A.masks hACA T p + exp2 p) q ∧ L ≤ mUnpair1 q at hrej
  obtain ⟨D, hD⟩ := not_forall.mp hrej
  refine ⟨D, fun w hw ↦ ?_⟩
  by_contra hn
  push Not at hn
  have hstage := (A.minimalTree_hasPath_iff hACA T hT w).mp hw p
  obtain ⟨c, hc, hcT⟩ := hstage D
  have hnode : NodeAgrees K (mPair D c) w :=
    (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
  have hnew : A.AvoidNode T (p + 1) (A.masks hACA T p + exp2 p) (mPair D c) := by
    apply (A.avoidNode_append_one_iff hACA.1.1.1 T
      (A.masks_invariant hACA T hT p).1).mpr
    refine ⟨hcT, fun t ht hb hhit ↦ ?_⟩
    have htD : t ≤ D := by simpa only [mUnpair1_mPair hACA.1.1.1] using ht
    exact hn t htD ((A.finiteHit_iff_nodeAgrees hACA hnode hb).mp hhit)
  exact hD ⟨mPair D c, hnew, by rw [mUnpair1_mPair hACA.1.1.1]⟩

theorem minimalTree_uniform_returns (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA A) :
    (A.minimalTree hACA T hT).UniformCylinderReturns hACA A := by
  intro p _ hmeet
  obtain ⟨D, hD⟩ := A.first_hit_bound hACA T hT p hmeet
  refine ⟨D + 1, lt_of_le_of_lt zero_le (ExpArith.lt_add_one D), fun w hw B ↦ ?_⟩
  have hshift := (A.minimalTree_invariant hACA T hT hinv) w hw (B + 1)
  obtain ⟨t, ht, hhit⟩ := hD (A.act hACA (B + 1) w) hshift
  refine ⟨t + (B + 1), lt_of_lt_of_le (ExpArith.lt_add_one B) le_add_self, ?_, ?_⟩
  · calc
      t + (B + 1) = (B + 1) + t := add_comm _ _
      _ ≤ (B + 1) + D := add_le_add (le_refl _) ht
      _ = B + (D + 1) := by ac_rfl
  · rw [A.act_add]
    exact hhit

def ExclusionBound (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p D : M) : Prop :=
  A.AvoidNonempty T (p + 1) (A.masks hACA T p + exp2 p) ∨
    ∀ q : M, D ≤ mUnpair1 q →
      ¬ A.AvoidNode T (p + 1) (A.masks hACA T p + exp2 p) q

theorem exclusionBound_arith (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ A.ExclusionBound hACA T (v 0) (v 1)) := by
  have hm := ArithFunction.of_isCodedFun hACA.1.1.1 (A.masks_coded hACA T)
  have hm3 : ArithFunction S (fun v : Fin 3 → M ↦ A.masks hACA T (v 0)) :=
    (hm.reindex (fun _ ↦ (0 : Fin 3))).congr (fun _ ↦ rfl)
  have happ3 : ArithFunction S (fun v : Fin 3 → M ↦ A.masks hACA T (v 0) + exp2 (v 0)) :=
    hm3.add ((ArithFunction.var 0).exp2)
  have hs3 : ArithFunction S (fun v : Fin 3 → M ↦ v 0 + 1) :=
    (ArithFunction.var 0).add (ArithFunction.const 1)
  let fs : Fin 3 → (Fin 3 → M) → M :=
    ![(fun v ↦ v 0 + 1), (fun v ↦ A.masks hACA T (v 0) + exp2 (v 0)), (fun v ↦ v 2)]
  have hfs : ∀ i, ArithFunction S (fs i) := by
    intro i
    fin_cases i
    · exact hs3
    · exact happ3
    · exact ArithFunction.var 2
  have hnode := (A.avoidNode_arith hACA.1.1.1 T).comp fs hfs
  have hlen : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 2)) :=
    ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var 2)
  have hbound := (((ArithFunction.var 1).le hlen).imp hnode.not).all
  have hm2 : ArithFunction S (fun v : Fin 2 → M ↦ A.masks hACA T (v 0)) :=
    (hm.reindex (fun _ ↦ (0 : Fin 2))).congr (fun _ ↦ rfl)
  have happ2 : ArithFunction S (fun v : Fin 2 → M ↦ A.masks hACA T (v 0) + exp2 (v 0)) :=
    hm2.add ((ArithFunction.var 0).exp2)
  have hs2 : ArithFunction S (fun v : Fin 2 → M ↦ v 0 + 1) :=
    (ArithFunction.var 0).add (ArithFunction.const 1)
  have hne := (A.avoidNonempty_arith hACA.1.1.1 T).comp
    ![(fun v : Fin 2 → M ↦ v 0 + 1),
      (fun v ↦ A.masks hACA T (v 0) + exp2 (v 0))]
    (fun i ↦ by fin_cases i; exact hs2; exact happ2)
  exact (hne.or hbound).congr (fun _ ↦ Iff.rfl)

theorem exists_coded_exclusion_bound (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) :
    ∃ b : M → M, IsCodedFun M S b ∧ ∀ p : M, A.ExclusionBound hACA T p (b p) := by
  classical
  apply (A.exclusionBound_arith hACA T).exists_coded_choice hACA
  intro p
  by_cases h : A.AvoidNonempty T (p + 1) (A.masks hACA T p + exp2 p)
  · exact ⟨0, Or.inl h⟩
  · change ¬ ∀ L : M, ∃ q : M,
      A.AvoidNode T (p + 1) (A.masks hACA T p + exp2 p) q ∧ L ≤ mUnpair1 q at h
    obtain ⟨D, hD⟩ := not_forall.mp h
    exact ⟨D, Or.inr (fun q hDq hq ↦ hD ⟨q, hq, hDq⟩)⟩

theorem hit_by_exclusion_bound (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) (p D : M)
    (hD : ∀ q : M, D ≤ mUnpair1 q →
      ¬ A.AvoidNode T (p + 1) (A.masks hACA T p + exp2 p) q)
    (w : CodedWord M S r) (hw : (A.minimalTree hACA T hT).HasPath w) :
    ∃ t : M, t ≤ D ∧ NodeAgrees K p (A.act hACA t w) := by
  classical
  by_contra hn
  push Not at hn
  have hstage := (A.minimalTree_hasPath_iff hACA T hT w).mp hw p
  obtain ⟨c, hc, hcT⟩ := hstage D
  have hnode : NodeAgrees K (mPair D c) w :=
    (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
  apply hD (mPair D c) (by rw [mUnpair1_mPair hACA.1.1.1])
  apply (A.avoidNode_append_one_iff hACA.1.1.1 T
    (A.masks_invariant hACA T hT p).1).mpr
  refine ⟨hcT, fun t ht hb hhit ↦ ?_⟩
  have htD : t ≤ D := by simpa only [mUnpair1_mPair hACA.1.1.1] using ht
  exact hn t htD ((A.finiteHit_iff_nodeAgrees hACA hnode hb).mp hhit)

theorem minimalTree_coded_return_bounds (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA A) :
    ∃ R : M → M, IsCodedFun M S R ∧ ∀ p : M, 0 < R p ∧
      ((∃ v : CodedWord M S r, (A.minimalTree hACA T hT).HasPath v ∧ NodeAgrees K p v) →
        ∀ w : CodedWord M S r, (A.minimalTree hACA T hT).HasPath w → ∀ B : M,
          ∃ n : M, B < n ∧ n ≤ B + R p ∧ NodeAgrees K p (A.act hACA n w)) := by
  obtain ⟨b, hb, hcert⟩ := A.exists_coded_exclusion_bound hACA T
  have hR : IsCodedFun M S (fun p ↦ b p + 1) :=
    ((ArithFunction.of_isCodedFun hACA.1.1.1 hb).add (ArithFunction.const 1)).isCodedFun hACA
  refine ⟨fun p ↦ b p + 1, hR, fun p ↦
    ⟨lt_of_le_of_lt zero_le (ExpArith.lt_add_one (b p)), fun hmeet w hw B ↦ ?_⟩⟩
  have hD := (hcert p).resolve_left (A.meeting_cylinder_rejected hACA T hT p hmeet)
  have hshift := (A.minimalTree_invariant hACA T hT hinv) w hw (B + 1)
  obtain ⟨t, ht, hhit⟩ :=
    A.hit_by_exclusion_bound hACA T hT p (b p) hD (A.act hACA (B + 1) w) hshift
  refine ⟨t + (B + 1), lt_of_lt_of_le (ExpArith.lt_add_one B) le_add_self, ?_, ?_⟩
  · calc
      t + (B + 1) = (B + 1) + t := add_comm _ _
      _ ≤ (B + 1) + b p := add_le_add (le_refl _) ht
      _ = B + (b p + 1) := by ac_rfl
  · rw [A.act_add]
    exact hhit

theorem exists_minimal_subsystem (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA A) :
    ∃ U : WordTree M S r K,
      U.UnboundedLengths ∧
      (∀ w : CodedWord M S r, U.HasPath w → T.HasPath w) ∧
      U.ForwardInvariant hACA A ∧ U.UniformCylinderReturns hACA A ∧
      U.DenseOrbits hACA A := by
  refine ⟨A.minimalTree hACA T hT, A.minimalTree_unbounded hACA T hT,
    fun _ hw ↦ A.minimalTree_path_inclusion hACA T hT hw,
    A.minimalTree_invariant hACA T hT hinv,
    A.minimalTree_uniform_returns hACA T hT hinv, ?_⟩
  exact WordTree.UniformCylinderReturns.denseOrbits hACA hr _ A
    (A.minimalTree_uniform_returns hACA T hT hinv)

end ReindexAction

end BoundedHindman
