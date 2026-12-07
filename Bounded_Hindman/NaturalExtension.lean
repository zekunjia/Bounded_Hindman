import Bounded_Hindman.SignedWords
import Bounded_Hindman.DynamicalCompactness

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem modelSub_eq_of_cross {a b c d : M} (hb : b ≤ a) (hd : d ≤ c)
    (h : a + d = c + b) : modelSub a b = modelSub c d := by
  apply add_left_cancel (a := b + d)
  calc
    b + d + modelSub a b = (b + modelSub a b) + d := by ring
    _ = a + d := by rw [add_modelSub_of_le hb]
    _ = c + b := h
    _ = (d + modelSub c d) + b := by rw [add_modelSub_of_le hd]
    _ = b + d + modelSub c d := by ring

namespace SignedWords

noncomputable def extend (hACA : ModelsACA0 M S) {r : M}
    (f : CodedWord M S r) : CodedWord M S r where
  val p := f (modelSub (mUnpair1 p) (mUnpair2 p))
  coded := by
    have hi := (ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))).modelSub
      (ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var 0))
    exact (((ArithFunction.of_isCodedFun hACA.1.1.1 f.coded).comp
      (fun _ ↦ fun v : Fin 1 → M ↦ modelSub (mUnpair1 (v 0)) (mUnpair2 (v 0)))
      (fun _ ↦ hi)).congr (fun _ ↦ rfl)).isCodedFun hACA
  bound p := f.bound _

@[simp] theorem extend_apply_pair (hACA : ModelsACA0 M S) {r : M}
    (f : CodedWord M S r) (a b : M) :
    extend hACA f (mPair a b) = f (modelSub a b) := by
  simp only [extend, mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]

@[simp] theorem extend_shift_pair (hACA : ModelsACA0 M S) {r : M}
    (f : CodedWord M S r) (n a b : M) :
    (positiveShift hACA.1.1.1).act hACA n (extend hACA f) (mPair a b) =
      f (modelSub (n + a) b) := by
  rw [ReindexAction.act_apply, positive_idx_pair, extend_apply_pair, add_comm a n]

noncomputable def extensionTree (hACA : ModelsACA0 M S) {r K : M}
    (f : CodedWord M S r) : WordTree M S r K :=
  ((positiveShift hACA.1.1.1).orbitFamily hACA (extend hACA f)).cofinalTree hACA

theorem extensionTree_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (f : CodedWord M S r) :
    (extensionTree hACA (K := K) f).UnboundedLengths :=
  CodedWordFamily.cofinalTree_unbounded hACA hr _

theorem extensionTree_invariant (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (f : CodedWord M S r) :
    (extensionTree hACA (K := K) f).ForwardInvariant hACA (positiveShift hACA.1.1.1) :=
  ReindexAction.orbit_cofinal_invariant _ hACA hr _

theorem extensionTree_coherent (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (f : CodedWord M S r) {z : CodedWord M S r}
    (hz : (extensionTree hACA (K := K) f).HasPath z) : SignedCoherent z := by
  have hlim := (CodedWordFamily.cofinalTree_hasPath_iff hACA hr
    ((positiveShift hACA.1.1.1).orbitFamily hACA (extend hACA f)) z).mp hz
  intro a b c d hcross
  let L := mPair a b + mPair c d + 1
  obtain ⟨N, hN, hagree⟩ := hlim L (b + d)
  have hb : b ≤ N + a := (le_self_add.trans (le_of_lt hN)).trans le_self_add
  have hd : d ≤ N + c := (le_add_self.trans (le_of_lt hN)).trans le_self_add
  have heq : modelSub (N + a) b = modelSub (N + c) d :=
    modelSub_eq_of_cross hb hd (by
      calc
        (N + a) + d = N + (a + d) := add_assoc _ _ _
        _ = N + (c + b) := by rw [hcross]
        _ = (N + c) + b := (add_assoc _ _ _).symm)
  have hab := hagree (mPair a b)
    (lt_of_le_of_lt le_self_add (ExpArith.lt_add_one (mPair a b + mPair c d)))
  have hcd := hagree (mPair c d)
    (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one (mPair a b + mPair c d)))
  change (positiveShift hACA.1.1.1).act hACA N (extend hACA f) (mPair a b) = _ at hab
  change (positiveShift hACA.1.1.1).act hACA N (extend hACA f) (mPair c d) = _ at hcd
  rw [extend_shift_pair] at hab hcd
  exact hab.symm.trans ((congrArg f.val heq).trans hcd)

theorem extensionTree_tails (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hinv : T.ForwardInvariant hACA ReindexAction.oneSidedShift)
    {f z : CodedWord M S r} (hf : T.HasPath f)
    (hz : (extensionTree hACA (K := K) f).HasPath z) (a b : M) :
    T.HasPath (tail hACA a b z) := by
  have hlim := (CodedWordFamily.cofinalTree_hasPath_iff hACA hr
    ((positiveShift hACA.1.1.1).orbitFamily hACA (extend hACA f)) z).mp hz
  intro n
  obtain ⟨N, hN, hagree⟩ := hlim ((tailMap hACA.1.1.1 a b).bound n) b
  let t := modelSub (N + a) b
  have hb : b ≤ N + a := (le_of_lt hN).trans le_self_add
  obtain ⟨c, hc, hcT⟩ := hinv f hf t n
  refine ⟨c, ⟨hc.1, fun i hi ↦ ?_⟩, hcT⟩
  have hmatch := hagree (mPair (a + i) b) ((tailMap hACA.1.1.1 a b).idx_lt_bound n i hi)
  change (positiveShift hACA.1.1.1).act hACA N (extend hACA f) (mPair (a + i) b) = _ at hmatch
  rw [extend_shift_pair, ← add_assoc N a i, modelSub_add_right_of_le hb i] at hmatch
  exact (hc.2 i hi).trans hmatch

theorem positive_eq_shift (hACA : ModelsACA0 M S) {r : M}
    (n : M) (w : CodedWord M S r) :
    (positiveShift hACA.1.1.1).act hACA n w = shift hACA n 0 w := by
  simp only [shift, ReindexAction.act_zero]

theorem negative_eq_shift (hACA : ModelsACA0 M S) {r : M}
    (n : M) (w : CodedWord M S r) :
    (negativeShift hACA.1.1.1).act hACA n w = shift hACA 0 n w := by
  simp only [shift, ReindexAction.act_zero]

theorem signed_invariant_of_minimal (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA (positiveShift hACA.1.1.1))
    (hdense : T.DenseOrbits hACA (positiveShift hACA.1.1.1))
    (hcoh : ∀ w, T.HasPath w → SignedCoherent w) :
    ∀ w, T.HasPath w → ∀ n m, T.HasPath (shift hACA n m w) := by
  intro w hw n m
  obtain ⟨v, hv, hvw⟩ := (positiveShift hACA.1.1.1).act_time_surjective_on_tree
    hACA hr T hT hinv hdense m w hw
  have heq : shift hACA 0 m w = v := by
    rw [← hvw, positive_eq_shift]
    exact shift_cancel hACA (hcoh v hv) 0 m
  have h := hinv v hv n
  rw [positive_eq_shift, ← heq, ← shift_add] at h
  simpa only [add_zero, zero_add] using h

theorem exists_minimal_signed_extension (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA ReindexAction.oneSidedShift) :
    ∃ U : WordTree M S r K, U.UnboundedLengths ∧
      U.ForwardInvariant hACA (positiveShift hACA.1.1.1) ∧
      U.UniformCylinderReturns hACA (positiveShift hACA.1.1.1) ∧
      U.DenseOrbits hACA (positiveShift hACA.1.1.1) ∧
      (∀ z, U.HasPath z → SignedCoherent z) ∧
      (∀ z, U.HasPath z → ∀ a b, T.HasPath (tail hACA a b z)) ∧
      (∀ z, U.HasPath z → ∀ n m, U.HasPath (shift hACA n m z)) := by
  obtain ⟨f, hf⟩ := T.hasPath_of_unbounded hACA hT
  obtain ⟨U, hU, hsub, hUi, hret, hdense⟩ :=
    (positiveShift hACA.1.1.1).exists_minimal_subsystem hACA hr
      (extensionTree hACA (K := K) f) (extensionTree_unbounded hACA hr f)
      (extensionTree_invariant hACA hr f)
  have hcoh : ∀ z, U.HasPath z → SignedCoherent z :=
    fun z hz ↦ extensionTree_coherent hACA hr f (hsub z hz)
  exact ⟨U, hU, hUi, hret, hdense, hcoh,
    fun z hz a b ↦ extensionTree_tails hACA hr T hinv hf (hsub z hz) a b,
    signed_invariant_of_minimal hACA hr U hU hUi hdense hcoh⟩

end SignedWords

end BoundedHindman
