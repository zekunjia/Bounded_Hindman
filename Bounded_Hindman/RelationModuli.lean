import Bounded_Hindman.RelationCompactness
import Bounded_Hindman.RegionalProximal

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace RelationModuli

noncomputable def compositionBadTree (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (t s : M) : WordTree M S r K :=
  (CodedReindexMap.tripleFirstThird hACA.1.1.1).treePreimage hACA
    ((CodedReindexMap.tripleSecondThird hACA.1.1.1).treePreimage hACA
      ((CodedReindexMap.row hACA.1.1.1 0).treePreimage hACA
        ((T.product hACA T).product hACA T) (T.pairNeighborhood hACA R s))
      (T.pairNeighborhood hACA R s))
    (T.outsidePairNeighborhood hACA R t)

noncomputable def compositionBadFamily (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) : WordTreeFamily M S r K := by
  let near := (T.pairNeighborhoodFamily hACA R).reindex hACA mUnpair2
    ((ArithFunction.mUnpair2 hACA.1.1.1 (.var 0)).isCodedFun hACA)
  let outside := (T.outsidePairNeighborhoodFamily hACA R).reindex hACA mUnpair1
    ((ArithFunction.mUnpair1 hACA.1.1.1 (.var 0)).isCodedFun hACA)
  let base := WordTreeFamily.const hACA ((T.product hACA T).product hACA T)
  let first := (CodedReindexFamily.const (CodedReindexMap.row hACA.1.1.1 0)).treePreimageFamily
    hACA base near
  let second := (CodedReindexFamily.const (CodedReindexMap.tripleSecondThird hACA.1.1.1)).treePreimageFamily
    hACA first near
  exact (CodedReindexFamily.const (CodedReindexMap.tripleFirstThird hACA.1.1.1)).treePreimageFamily
    hACA second outside

theorem compositionBadFamily_apply (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (t s : M) :
    compositionBadFamily hACA T R (mPair t s) = compositionBadTree hACA T R t s := by
  simp only [compositionBadFamily, WordTreeFamily.reindex, WordTreeFamily.const,
    CodedReindexFamily.treePreimageFamily, CodedReindexFamily.const,
    WordTree.pairNeighborhoodFamily, WordTree.outsidePairNeighborhoodFamily,
    mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1, compositionBadTree]

theorem compositionBadTree_mono (hACA : ModelsACA0 M S) {r K t s s' : M}
    (T R : WordTree M S r K) (hss' : s ≤ s') :
    (compositionBadTree hACA T R t s').nodes ⊆ (compositionBadTree hACA T R t s).nodes := by
  have hnear := T.pairNeighborhoodFamily_decreasing hACA R s s' hss'
  exact CodedReindexMap.treePreimage_mono _ hACA
    (CodedReindexMap.treePreimage_mono _ hACA
      (CodedReindexMap.treePreimage_mono _ hACA (fun _ h ↦ h) hnear) hnear)
    (fun _ h ↦ h)

theorem compositionBadTree_triple_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T R : WordTree M S r K) (t s : M)
    (x y z : CodedWord M S r) :
    (compositionBadTree hACA T R t s).HasPath (CodedWord.triple hACA hr0 x y z) ↔
      T.HasPath x ∧ T.HasPath y ∧ T.HasPath z ∧
      R.PairNear hACA s (CodedWord.pair hACA hr0 x y) ∧
      R.PairNear hACA s (CodedWord.pair hACA hr0 y z) ∧
      ¬ R.PairNear hACA t (CodedWord.pair hACA hr0 x z) := by
  simp only [compositionBadTree, CodedReindexMap.treePreimage_hasPath_iff _ hACA hr,
    CodedReindexMap.tripleFirstThird_act, CodedReindexMap.tripleSecondThird_act]
  have hrow : (CodedReindexMap.row hACA.1.1.1 0).act hACA
      (CodedWord.triple hACA hr0 x y z) = CodedWord.pair hACA hr0 x y :=
    CodedWord.row_pair_zero hACA hr0 _ _
  rw [hrow]
  simp only [WordTree.triple_hasPath_iff hACA hr0 hr,
    WordTree.pairNeighborhood_hasPath_iff, WordTree.outsidePairNeighborhood_hasPath_iff,
    WordTree.product_pair_hasPath_iff hACA hr0 hr]
  tauto

theorem compositionBadTree_base (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T R : WordTree M S r K) {t s : M}
    {w : CodedWord M S r} (hw : (compositionBadTree hACA T R t s).HasPath w) :
    ((T.product hACA T).product hACA T).HasPath w := by
  have h1 := ((CodedReindexMap.tripleFirstThird hACA.1.1.1).treePreimage_hasPath_iff
    hACA hr _ _ w).mp hw
  have h2 := ((CodedReindexMap.tripleSecondThird hACA.1.1.1).treePreimage_hasPath_iff
    hACA hr _ _ w).mp h1.1
  exact (((CodedReindexMap.row hACA.1.1.1 0).treePreimage_hasPath_iff
    hACA hr _ _ w).mp h2.1).1

def CompositionRadius (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (t s : M) : Prop :=
  t ≤ s ∧ ¬ (compositionBadTree hACA T R t s).UnboundedLengths

theorem compositionRadius_arith (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ CompositionRadius hACA T R (v 0) (v 1)) := by
  have hp : ArithFunction S (fun v : Fin 2 → M ↦ mPair (v 0) (v 1)) :=
    ArithFunction.mPair hACA.1.1.1 (.var 0) (.var 1)
  have hU := ((compositionBadFamily hACA T R).unbounded_definable hACA.1.1.1).comp
    (fun _ ↦ fun v : Fin 2 → M ↦ mPair (v 0) (v 1)) (fun _ ↦ hp)
  exact (((ArithFunction.var (0 : Fin 2)).le (.var 1)).and hU.not).congr
    (fun v ↦ by simp only [CompositionRadius, compositionBadFamily_apply])

theorem exists_compositionRadius (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T R : WordTree M S r K)
    (hRpad : ∀ w : CodedWord M S r, R.HasPath w → w.PairPadded)
    (htrans : ∀ x y z : CodedWord M S r,
      R.Relation hACA hr0 x y → R.Relation hACA hr0 y z → R.Relation hACA hr0 x z)
    (t : M) : ∃ s : M, CompositionRadius hACA T R t s := by
  classical
  by_contra hnone
  have hU (a : M) : (compositionBadTree hACA T R t (t + a)).UnboundedLengths := by
    by_contra h
    exact hnone ⟨t + a, le_self_add, h⟩
  let f : M → M := fun a ↦ mPair t (t + a)
  have hf : IsCodedFun M S f :=
    (ArithFunction.mPair hACA.1.1.1 (.const t)
      ((ArithFunction.const t).add (.var 0))).isCodedFun hACA
  let F := (compositionBadFamily hACA T R).reindex hACA f hf
  have hFa (a : M) : F a = compositionBadTree hACA T R t (t + a) :=
    compositionBadFamily_apply hACA T R _ _
  have hdec : F.Decreasing := by
    intro a b hab
    rw [hFa a, hFa b]
    exact compositionBadTree_mono hACA T R (add_le_add le_rfl hab)
  obtain ⟨w, hw⟩ := F.exists_common_path hACA hdec (fun a ↦ by rw [hFa a]; exact hU a)
  have hbase := compositionBadTree_base hACA hr T R (by rw [← hFa 0]; exact hw 0)
  obtain ⟨xy, z, hxy, hz, heq⟩ :=
    ((T.product hACA T).product_hasPath_iff_exists_pair hACA hr0 hr T w).mp hbase
  obtain ⟨x, y, hx, hy, heqxy⟩ := (T.product_hasPath_iff_exists_pair hACA hr0 hr T xy).mp hxy
  have hwtriple : CodedWord.triple hACA hr0 x y z = w := by
    change CodedWord.pair hACA hr0 (CodedWord.pair hACA hr0 x y) z = w
    rw [heqxy, heq]
  have hbad (a : M) := (compositionBadTree_triple_iff hACA hr0 hr T R t (t + a) x y z).mp
    (by rw [hwtriple, ← hFa a]; exact hw a)
  have hRxy : R.Relation hACA hr0 x y :=
    (R.forall_pairNear_iff_hasPath hACA hr0 hRpad _
      (CodedWord.pair_padded hACA hr0 x y)).mp (fun a ↦
        R.pairNear_mono hACA le_add_self (hbad a).2.2.2.1)
  have hRyz : R.Relation hACA hr0 y z :=
    (R.forall_pairNear_iff_hasPath hACA hr0 hRpad _
      (CodedWord.pair_padded hACA hr0 y z)).mp (fun a ↦
        R.pairNear_mono hACA le_add_self (hbad a).2.2.2.2.1)
  exact (hbad 0).2.2.2.2.2 (R.pairNear_self hACA (htrans x y z hRxy hRyz))

theorem CompositionRadius.apply (hACA : ModelsACA0 M S) {r K t s : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) {T R : WordTree M S r K}
    (h : CompositionRadius hACA T R t s)
    {x y z : CodedWord M S r} (hx : T.HasPath x) (hy : T.HasPath y) (hz : T.HasPath z)
    (hxy : R.PairNear hACA s (CodedWord.pair hACA hr0 x y))
    (hyz : R.PairNear hACA s (CodedWord.pair hACA hr0 y z)) :
    R.PairNear hACA t (CodedWord.pair hACA hr0 x z) := by
  classical
  by_contra hno
  apply h.2
  apply (compositionBadTree hACA T R t s).unbounded_of_hasPath hACA.1.1.1
  exact (compositionBadTree_triple_iff hACA hr0 hr T R t s x y z).mpr
    ⟨hx, hy, hz, hxy, hyz, hno⟩

theorem exists_triple_composition_modulus (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T R : WordTree M S r K)
    (hRpad : ∀ w : CodedWord M S r, R.HasPath w → w.PairPadded)
    (htrans : ∀ x y z : CodedWord M S r,
      R.Relation hACA hr0 x y → R.Relation hACA hr0 y z → R.Relation hACA hr0 x z) :
    ∃ ell : M → M, IsCodedFun M S ell ∧ ∀ t : M, t ≤ ell t ∧
      ∀ x y z w : CodedWord M S r,
        T.HasPath x → T.HasPath y → T.HasPath z → T.HasPath w →
        R.PairNear hACA (ell t) (CodedWord.pair hACA hr0 x y) →
        R.PairNear hACA (ell t) (CodedWord.pair hACA hr0 y z) →
        R.PairNear hACA (ell t) (CodedWord.pair hACA hr0 z w) →
        R.PairNear hACA t (CodedWord.pair hACA hr0 x w) := by
  obtain ⟨f, hf, hgood⟩ := ArithDefinable.exists_coded_choice
    (R := fun t s ↦ CompositionRadius hACA T R t s)
    (compositionRadius_arith hACA T R) hACA
    (exists_compositionRadius hACA hr0 hr T R hRpad htrans)
  have hff := ArithFunction.of_isCodedFun hACA.1.1.1 hf
  have hcode : IsCodedFun M S (fun t ↦ f (f t)) :=
    (hff.comp (fun _ ↦ fun v : Fin 1 → M ↦ f (v 0)) (fun _ ↦ hff)).isCodedFun hACA
  refine ⟨fun t ↦ f (f t), hcode, fun t ↦ ⟨(hgood t).1.trans (hgood (f t)).1, ?_⟩⟩
  intro x y z w hx hy hz hw hxy hyz hzw
  have hxz := (hgood (f t)).apply hACA hr0 hr hx hy hz hxy hyz
  exact (hgood t).apply hACA hr0 hr hx hz hw hxz
    (R.pairNear_mono hACA (hgood (f t)).1 hzw)

noncomputable def signedMap (hI0 : ModelsISigma 0 M S) (n m : M) : CodedReindexMap M S where
  idx := RegionalRelation.index n m
  idx_arith := (RegionalRelation.index_arith hI0).comp
    ![(fun _ : Fin 1 → M ↦ n), (fun _ : Fin 1 → M ↦ m), (fun v : Fin 1 → M ↦ v 0)]
    (fun i ↦ by fin_cases i; exact .const n; exact .const m; exact .var 0)
  bound := RegionalRelation.windowBound n m
  bound_arith := ArithFunction.rowBound ((ArithFunction.var 0).add (.const n))
    ((ArithFunction.var 0).add (.const m))
  idx_lt_bound _ _ hi := RegionalRelation.index_lt_bound hI0 n m hi

@[simp] theorem signedMap_act (hACA : ModelsACA0 M S) {r : M} (n m : M)
    (w : CodedWord M S r) :
    (signedMap hACA.1.1.1 n m).act hACA w = SignedWords.shift hACA n m w :=
  CodedWord.ext (fun i ↦ (RegionalRelation.shift_apply_index hACA n m w i).symm)

noncomputable def signedPairMap (hI0 : ModelsISigma 0 M S) (n m : M) : CodedReindexMap M S :=
  CodedReindexMap.selectRows hI0
    ((signedMap hI0 n m).comp (CodedReindexMap.row hI0 0))
    ((signedMap hI0 n m).comp (CodedReindexMap.row hI0 1))

@[simp] theorem signedPairMap_act_pair (hACA : ModelsACA0 M S) {r : M}
    (hr0 : 0 < r) (n m : M) (x y : CodedWord M S r) :
    (signedPairMap hACA.1.1.1 n m).act hACA (CodedWord.pair hACA hr0 x y) =
      CodedWord.pair hACA hr0 (SignedWords.shift hACA n m x) (SignedWords.shift hACA n m y) := by
  dsimp only [signedPairMap]
  rw [CodedReindexMap.selectRows_act hACA _ _ hr0 _
    (CodedWord.pair_padded hACA hr0 x y), CodedReindexMap.comp_act,
    CodedReindexMap.comp_act]
  change CodedWord.pair hACA hr0
      ((signedMap hACA.1.1.1 n m).act hACA (CodedWord.row hACA 0 (CodedWord.pair hACA hr0 x y)))
      ((signedMap hACA.1.1.1 n m).act hACA (CodedWord.row hACA 1 (CodedWord.pair hACA hr0 x y))) = _
  rw [CodedWord.row_pair_zero, CodedWord.row_pair_one, signedMap_act, signedMap_act]

theorem signedPairMap_arith (hI0 : ModelsISigma 0 M S) :
    ArithFunction S (fun v : Fin 3 → M ↦ (signedPairMap hI0 (v 0) (v 1)).idx (v 2)) := by
  classical
  have hrow := ArithFunction.mUnpair1 hI0 (ArithFunction.var (2 : Fin 3))
  have hcol := ArithFunction.mUnpair2 hI0 (ArithFunction.var (2 : Fin 3))
  have hidx : ArithFunction S (fun v : Fin 3 → M ↦
      RegionalRelation.index (v 0) (v 1) (mUnpair2 (v 2))) :=
    (RegionalRelation.index_arith hI0).comp
      ![(fun v : Fin 3 → M ↦ v 0), (fun v : Fin 3 → M ↦ v 1),
        (fun v : Fin 3 → M ↦ mUnpair2 (v 2))]
      (fun i ↦ by fin_cases i; exact .var 0; exact .var 1; exact hcol)
  exact ArithFunction.ite (hrow.eq (.const 0)) (ArithFunction.mPair hI0 (.const 0) hidx)
    (ArithFunction.ite (hrow.eq (.const 1)) (ArithFunction.mPair hI0 (.const 1) hidx) (.var 2))

noncomputable def signedPairFamily (hI0 : ModelsISigma 0 M S) (f : M → M)
    (hf : ArithFunction S (fun v : Fin 1 → M ↦ f (v 0))) : CodedReindexFamily M S where
  map a := signedPairMap hI0 (mUnpair1 (f a)) (mUnpair2 (f a))
  arith := by
    have he : ArithFunction S (fun v : Fin 2 → M ↦ f (v 0)) := hf.reindex (fun _ ↦ 0)
    have hn := ArithFunction.mUnpair1 hI0 he
    have hm := ArithFunction.mUnpair2 hI0 he
    exact (signedPairMap_arith hI0).comp
      ![(fun v : Fin 2 → M ↦ mUnpair1 (f (v 0))),
        (fun v : Fin 2 → M ↦ mUnpair2 (f (v 0))), (fun v : Fin 2 → M ↦ v 1)]
      (fun i ↦ by fin_cases i; exact hn; exact hm; exact .var 1)

noncomputable def shiftBadTree (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (t s n m : M) : WordTree M S r K :=
  (signedPairMap hACA.1.1.1 n m).treePreimage hACA (T.pairNeighborhood hACA R s)
    (T.outsidePairNeighborhood hACA R t)

noncomputable def shiftBadFamily (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) : WordTreeFamily M S r K := by
  let near := (T.pairNeighborhoodFamily hACA R).reindex hACA
    (fun a ↦ mUnpair2 (mUnpair1 a))
    ((ArithFunction.mUnpair2 hACA.1.1.1
      (ArithFunction.mUnpair1 hACA.1.1.1 (.var 0))).isCodedFun hACA)
  let outside := (T.outsidePairNeighborhoodFamily hACA R).reindex hACA
    (fun a ↦ mUnpair1 (mUnpair1 a))
    ((ArithFunction.mUnpair1 hACA.1.1.1
      (ArithFunction.mUnpair1 hACA.1.1.1 (.var 0))).isCodedFun hACA)
  exact (signedPairFamily hACA.1.1.1 mUnpair2
    (ArithFunction.mUnpair2 hACA.1.1.1 (.var 0))).treePreimageFamily hACA near outside

theorem shiftBadFamily_apply (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (t s n m : M) :
    shiftBadFamily hACA T R (mPair (mPair t s) (mPair n m)) = shiftBadTree hACA T R t s n m := by
  simp only [shiftBadFamily, WordTreeFamily.reindex, CodedReindexFamily.treePreimageFamily,
    signedPairFamily, WordTree.pairNeighborhoodFamily, WordTree.outsidePairNeighborhoodFamily,
    mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1, shiftBadTree]

theorem shiftBadTree_pair_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T R : WordTree M S r K) (t s n m : M)
    (x y : CodedWord M S r) :
    (shiftBadTree hACA T R t s n m).HasPath (CodedWord.pair hACA hr0 x y) ↔
      T.HasPath x ∧ T.HasPath y ∧ R.PairNear hACA s (CodedWord.pair hACA hr0 x y) ∧
      T.HasPath (SignedWords.shift hACA n m x) ∧ T.HasPath (SignedWords.shift hACA n m y) ∧
      ¬ R.PairNear hACA t (CodedWord.pair hACA hr0
        (SignedWords.shift hACA n m x) (SignedWords.shift hACA n m y)) := by
  simp only [shiftBadTree, CodedReindexMap.treePreimage_hasPath_iff _ hACA hr,
    signedPairMap_act_pair, WordTree.pairNeighborhood_hasPath_iff,
    WordTree.outsidePairNeighborhood_hasPath_iff, WordTree.product_pair_hasPath_iff hACA hr0 hr]
  tauto

def ShiftRadius (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) (t s : M) : Prop :=
  t ≤ s ∧ ∀ n m : M, ¬ (shiftBadTree hACA T R t s n m).UnboundedLengths

theorem shiftRadius_arith (hACA : ModelsACA0 M S) {r K : M}
    (T R : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ ShiftRadius hACA T R (v 0) (v 1)) := by
  have hparam : ArithFunction S (fun v : Fin 4 → M ↦
      mPair (mPair (v 0) (v 1)) (mPair (v 2) (v 3))) :=
    ArithFunction.mPair hACA.1.1.1
      (ArithFunction.mPair hACA.1.1.1 (.var 0) (.var 1))
      (ArithFunction.mPair hACA.1.1.1 (.var 2) (.var 3))
  have hU := ((shiftBadFamily hACA T R).unbounded_definable hACA.1.1.1).comp
    (fun _ ↦ fun v : Fin 4 → M ↦ mPair (mPair (v 0) (v 1)) (mPair (v 2) (v 3)))
    (fun _ ↦ hparam)
  exact (((ArithFunction.var (0 : Fin 2)).le (.var 1)).and hU.not.all.all).congr
    (fun v ↦ by simp [ShiftRadius, Fin.snoc, shiftBadFamily_apply])

theorem ShiftRadius.apply (hACA : ModelsACA0 M S) {r K t s : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) {T R : WordTree M S r K}
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ n m : M,
      T.HasPath (SignedWords.shift hACA n m w))
    (h : ShiftRadius hACA T R t s) {x y : CodedWord M S r}
    (hx : T.HasPath x) (hy : T.HasPath y)
    (hxy : R.PairNear hACA s (CodedWord.pair hACA hr0 x y)) (n m : M) :
    R.PairNear hACA t (CodedWord.pair hACA hr0
      (SignedWords.shift hACA n m x) (SignedWords.shift hACA n m y)) := by
  classical
  by_contra hno
  apply h.2 n m
  apply (shiftBadTree hACA T R t s n m).unbounded_of_hasPath hACA.1.1.1
  exact (shiftBadTree_pair_iff hACA hr0 hr T R t s n m x y).mpr
    ⟨hx, hy, hxy, hInv x hx n m, hInv y hy n m, hno⟩

theorem exists_shiftRadius (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ n m : M,
      T.HasPath (SignedWords.shift hACA n m w))
    (hCoherent : ∀ w : CodedWord M S r, T.HasPath w → SignedCoherent w)
    (hprox : ∀ x y : CodedWord M S r, RegionalRelation.Related hACA T x y →
      RegionalRelation.PositiveProximal hACA x y)
    (t : M) : ∃ s : M, ShiftRadius hACA T (RegionalRelation.tree hACA T) t s := by
  classical
  let R := RegionalRelation.tree hACA T
  by_contra hnone
  have htotal (a : M) : ∃ q : M,
      (shiftBadFamily hACA T R (mPair (mPair t (t + a)) q)).UnboundedLengths := by
    by_contra hno
    apply hnone
    refine ⟨t + a, le_self_add, fun n m hU ↦ ?_⟩
    apply hno
    refine ⟨mPair n m, ?_⟩
    rw [shiftBadFamily_apply]
    exact hU
  have hparam : ArithFunction S (fun v : Fin 2 → M ↦ mPair (mPair t (t + v 0)) (v 1)) :=
    ArithFunction.mPair hACA.1.1.1
      (ArithFunction.mPair hACA.1.1.1 (.const t) ((ArithFunction.const t).add (.var 0))) (.var 1)
  have htest : ArithDefinable S (fun v : Fin 2 → M ↦
      (shiftBadFamily hACA T R (mPair (mPair t (t + v 0)) (v 1))).UnboundedLengths) :=
    ((shiftBadFamily hACA T R).unbounded_definable hACA.1.1.1).comp
      (fun _ ↦ fun v : Fin 2 → M ↦ mPair (mPair t (t + v 0)) (v 1)) (fun _ ↦ hparam)
  obtain ⟨time, htime, htimebad⟩ := ArithDefinable.exists_coded_choice
    (R := fun a q ↦ (shiftBadFamily hACA T R (mPair (mPair t (t + a)) q)).UnboundedLengths)
    htest hACA htotal
  have htimef := ArithFunction.of_isCodedFun hACA.1.1.1 htime
  let code := fun a ↦ mPair (mPair t (t + a)) (time a)
  have hcode : IsCodedFun M S code :=
    (ArithFunction.mPair hACA.1.1.1
      (ArithFunction.mPair hACA.1.1.1 (.const t) ((ArithFunction.const t).add (.var 0)))
      htimef).isCodedFun hACA
  let F := (shiftBadFamily hACA T R).reindex hACA code hcode
  obtain ⟨W, hW⟩ := F.exists_path_family hACA htimebad
  have hWbad (a : M) :
      (shiftBadTree hACA T R t (t + a) (mUnpair1 (time a)) (mUnpair2 (time a))).HasPath (W a) := by
    have h := hW a
    change (shiftBadFamily hACA T R (mPair (mPair t (t + a)) (time a))).HasPath (W a) at h
    have heq := shiftBadFamily_apply hACA T R t (t + a) (mUnpair1 (time a)) (mUnpair2 (time a))
    rw [mPair_mUnpair hACA.1.1.1] at heq
    rwa [← heq]
  let P := signedPairFamily hACA.1.1.1 time htimef
  let Y := P.actFamily hACA W
  have hWnear (a : M) : (T.pairNeighborhood hACA R (t + a)).HasPath (W a) :=
    (((signedPairMap hACA.1.1.1 (mUnpair1 (time a)) (mUnpair2 (time a))).treePreimage_hasPath_iff
      hACA hr _ _ _).mp (hWbad a)).1
  have hYout (a : M) : (T.outsidePairNeighborhood hACA R t).HasPath (Y a) :=
    (((signedPairMap hACA.1.1.1 (mUnpair1 (time a)) (mUnpair2 (time a))).treePreimage_hasPath_iff
      hACA hr _ _ _).mp (hWbad a)).2
  obtain ⟨z, hz⟩ := (W.pair hACA hr0 Y).exists_cofinal_limit hACA hr
  have hleft : W.CofinalLimit (z.row hACA 0) := hz.pair_left hACA hr0
  have hright : Y.CofinalLimit (z.row hACA 1) := hz.pair_right hACA hr0
  have hinput (s : M) : (T.pairNeighborhood hACA R s).HasPath (z.row hACA 0) := by
    apply W.hasPath_of_cofinalTail _ hleft s
    intro a ha
    have h := (T.pairNeighborhood_hasPath_iff hACA R (t + a) (W a)).mp (hWnear a)
    exact (T.pairNeighborhood_hasPath_iff hACA R s (W a)).mpr
      ⟨h.1, R.pairNear_mono hACA (ha.le.trans le_add_self) h.2⟩
  have hRpad : ∀ q : CodedWord M S r, R.HasPath q → q.PairPadded :=
    fun q hq ↦ RegionalRelation.tree_path_padded hACA hr T hq
  have hI := (T.pairNeighborhood_intersection hACA hr0 hr R hRpad (z.row hACA 0)).mp hinput
  have hO := Y.hasPath_of_cofinalLimit (T.outsidePairNeighborhood hACA R t) hright hYout
  have hO' := (T.outsidePairNeighborhood_hasPath_iff hACA R t (z.row hACA 1)).mp hO
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (T.product_hasPath_iff_exists_pair hACA hr0 hr T (z.row hACA 0)).mp hI.1
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    (T.product_hasPath_iff_exists_pair hACA hr0 hr T (z.row hACA 1)).mp hO'.1
  have hQuv : RegionalRelation.Related hACA T u v :=
    (RegionalRelation.related_iff_tree_path hACA hr0 hr T u v).mpr (by rw [huv]; exact hI.2)
  have hPuv := hprox u v hQuv
  have hQxy : RegionalRelation.Related hACA T x y := by
    intro s
    obtain ⟨k, _, hmeetuv⟩ := hPuv s 0
    let N := RegionalRelation.windowBound k 0 s
    let L := max (WordTree.pairWindow N) (WordTree.pairWindow s)
    obtain ⟨a, _, hagree⟩ := hz (WordTree.pairWindow L) 0
    have hrows := WordTree.agree_two_rows hACA hagree
    have hWa : WordAgree (W a) (z.row hACA 0) L := by
      simpa only [CodedWordFamily.pair, CodedWord.row_pair_zero] using hrows.1
    have hYa : WordAgree (Y a) (z.row hACA 1) L := by
      simpa only [CodedWordFamily.pair, CodedWord.row_pair_one] using hrows.2
    have hWprod := ((T.pairNeighborhood_hasPath_iff hACA R (t + a) (W a)).mp (hWnear a)).1
    obtain ⟨u', v', hu', hv', hu'v'⟩ :=
      (T.product_hasPath_iff_exists_pair hACA hr0 hr T (W a)).mp hWprod
    have hYeq : Y a = CodedWord.pair hACA hr0
        (SignedWords.shift hACA (mUnpair1 (time a)) (mUnpair2 (time a)) u')
        (SignedWords.shift hACA (mUnpair1 (time a)) (mUnpair2 (time a)) v') := by
      change (signedPairMap hACA.1.1.1 (mUnpair1 (time a)) (mUnpair2 (time a))).act hACA (W a) = _
      rw [← hu'v', signedPairMap_act_pair]
    have hbefore := WordTree.agree_two_rows hACA (hWa.mono (le_max_left _ _))
    have huapp : WordAgree u' u N := by
      simpa only [← hu'v', ← huv, CodedWord.row_pair_zero] using hbefore.1
    have hvapp : WordAgree v' v N := by
      simpa only [← hu'v', ← huv, CodedWord.row_pair_one] using hbefore.2
    have hafter := WordTree.agree_two_rows hACA (hYa.mono (le_max_right _ _))
    have hxapp : WordAgree
        (SignedWords.shift hACA (mUnpair1 (time a)) (mUnpair2 (time a)) u') x s := by
      simpa only [hYeq, ← hxy, CodedWord.row_pair_zero] using hafter.1
    have hyapp : WordAgree
        (SignedWords.shift hACA (mUnpair1 (time a)) (mUnpair2 (time a)) v') y s := by
      simpa only [hYeq, ← hxy, CodedWord.row_pair_one] using hafter.2
    have hmeet : WordAgree
        ((SignedWords.positiveShift hACA.1.1.1).act hACA k u')
        ((SignedWords.positiveShift hACA.1.1.1).act hACA k v') s := by
      have huShift := RegionalRelation.shift_agree hACA k 0 huapp
      have hvShift := RegionalRelation.shift_agree hACA k 0 hvapp
      simp only [SignedWords.shift, ReindexAction.act_zero] at huShift hvShift
      exact huShift.trans (hmeetuv.trans hvShift.symm)
    refine ⟨SignedWords.shift hACA (mUnpair1 (time a)) (mUnpair2 (time a)) u',
      SignedWords.shift hACA (mUnpair1 (time a)) (mUnpair2 (time a)) v',
      hInv u' hu' _ _, hInv v' hv' _ _, mUnpair2 (time a) + k, mUnpair1 (time a),
      hxapp, hyapp, ?_⟩
    rw [RegionalRelation.undo_shift_with_forward hACA (hCoherent u' hu'),
      RegionalRelation.undo_shift_with_forward hACA (hCoherent v' hv')]
    exact hmeet
  apply hO'.2
  apply R.pairNear_self hACA
  rw [← hxy]
  exact (RegionalRelation.related_iff_tree_path hACA hr0 hr T x y).mp hQxy

theorem exists_signed_shift_modulus (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ n m : M,
      T.HasPath (SignedWords.shift hACA n m w))
    (hCoherent : ∀ w : CodedWord M S r, T.HasPath w → SignedCoherent w)
    (hprox : ∀ x y : CodedWord M S r, RegionalRelation.Related hACA T x y →
      RegionalRelation.PositiveProximal hACA x y) :
    ∃ e : M → M, IsCodedFun M S e ∧ ∀ s : M, s ≤ e s ∧
      ∀ x y : CodedWord M S r, T.HasPath x → T.HasPath y →
        (RegionalRelation.tree hACA T).PairNear hACA (e s) (CodedWord.pair hACA hr0 x y) →
        ∀ n m : M, (RegionalRelation.tree hACA T).PairNear hACA s
          (CodedWord.pair hACA hr0 (SignedWords.shift hACA n m x) (SignedWords.shift hACA n m y)) := by
  obtain ⟨e, he, hgood⟩ := ArithDefinable.exists_coded_choice
    (R := fun s t ↦ ShiftRadius hACA T (RegionalRelation.tree hACA T) s t)
    (shiftRadius_arith hACA T (RegionalRelation.tree hACA T)) hACA
    (exists_shiftRadius hACA hr0 hr T hInv hCoherent hprox)
  exact ⟨e, he, fun s ↦ ⟨(hgood s).1, fun _ _ hx hy hxy n m ↦
    (hgood s).apply hACA hr0 hr hInv hx hy hxy n m⟩⟩

end RelationModuli

end BoundedHindman
