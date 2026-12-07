import Bounded_Hindman.JointReturnCore
import Bounded_Hindman.NoSolutionSystem
import Bounded_Hindman.JointToAffine
import Bounded_Hindman.RegionalProximal
import Bounded_Hindman.RegionalTransitivity
import Bounded_Hindman.RelationModuli

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace RegionalRelation

theorem tree_positive_invariant (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ n m : M,
      T.HasPath (SignedWords.shift hACA n m w)) :
    (tree hACA T).ForwardInvariant hACA (ReindexAction.rowProduct hACA.1.1.1
      (SignedWords.positiveShift hACA.1.1.1) (SignedWords.positiveShift hACA.1.1.1)) := by
  have hpos : T.ForwardInvariant hACA (SignedWords.positiveShift hACA.1.1.1) := by
    intro w hw n
    simpa only [SignedWords.shift, ReindexAction.act_zero] using hInv w hw n 0
  intro w hw n
  have hw' := (tree_hasPath_iff hACA T w).mp hw
  apply (tree_hasPath_iff hACA T _).mpr
  refine ⟨T.product_forwardInvariant hACA hr T _ _ hpos hpos w hw'.1 n, ?_⟩
  rw [ReindexAction.rowProduct_row_zero, ReindexAction.rowProduct_row_one]
  simpa only [SignedWords.shift, ReindexAction.act_zero] using hw'.2.shift hACA hInv n 0

end RegionalRelation

namespace MinimalSignedSourceSystem

theorem exists_joint_returns_of_control {hACA : ModelsACA0 M S} {r K : M}
    {d : CodedWord M S r} (sys : MinimalSignedSourceSystem hACA d K)
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (t : M → M) (ht : IsCodedFun M S t)
    (hcontrol : ReferenceControl hACA hr0 (SignedWords.positiveShift hACA.1.1.1)
      sys.tree (RegionalRelation.tree hACA sys.tree) t) :
    ∃ z : CodedWord M S r, sys.tree.HasPath z ∧ JointReturns hACA d z := by
  have hsub (u : CodedWord M S r) (hu : (RegionalRelation.tree hACA sys.tree).HasPath u) :
      (sys.tree.product hACA sys.tree).HasPath u :=
    ((RegionalRelation.tree_hasPath_iff hACA sys.tree u).mp hu).1
  have hprox (u : CodedWord M S r) (hu : (RegionalRelation.tree hACA sys.tree).HasPath u) :
      RegionalRelation.PositiveProximal hACA (u.row hACA 0) (u.row hACA 1) :=
    ((RegionalRelation.tree_hasPath_iff hACA sys.tree u).mp hu).2.positiveProximal
      hACA hr sys.tree sys.signed_invariant sys.coherent sys.returns sys.nonsensitive
  exact exists_joint_cofinal_of_reference_control hACA hr0 hr sys.tree sys.nonempty
    sys.invariant sys.dense (SignedWords.extend hACA d) sys.sources
    (RegionalRelation.tree hACA sys.tree) hsub
    (RegionalRelation.tree_positive_invariant hACA hr sys.tree sys.signed_invariant)
    hprox t ht hcontrol

theorem exists_joint_returns {hACA : ModelsACA0 M S} {r K : M}
    {d : CodedWord M S r} (sys : MinimalSignedSourceSystem hACA d K)
    (hr0 : 0 < r) (hr : r ≤ exp2 K) :
    ∃ z : CodedWord M S r, sys.tree.HasPath z ∧ JointReturns hACA d z := by
  let R := RegionalRelation.tree hACA sys.tree
  have hpad (w : CodedWord M S r) (hw : R.HasPath w) : w.PairPadded :=
    RegionalRelation.tree_path_padded hACA hr sys.tree hw
  have hdiag (x : CodedWord M S r) (hx : sys.tree.HasPath x) :
      R.HasPath (CodedWord.pair hACA hr0 x x) :=
    (RegionalRelation.related_iff_tree_path hACA hr0 hr sys.tree x x).mp
      (RegionalRelation.Related.refl hACA hx)
  have hsym (x y : CodedWord M S r) (hxy : R.HasPath (CodedWord.pair hACA hr0 x y)) :
      R.HasPath (CodedWord.pair hACA hr0 y x) :=
    (RegionalRelation.related_iff_tree_path hACA hr0 hr sys.tree y x).mp
      (((RegionalRelation.related_iff_tree_path hACA hr0 hr sys.tree x y).mpr hxy).symm hACA)
  have htrans (x y z : CodedWord M S r)
      (hxy : R.Relation hACA hr0 x y) (hyz : R.Relation hACA hr0 y z) :
      R.Relation hACA hr0 x z := by
    have hxy' := (RegionalRelation.related_iff_tree_path hACA hr0 hr sys.tree x y).mpr hxy
    have hyz' := (RegionalRelation.related_iff_tree_path hACA hr0 hr sys.tree y z).mpr hyz
    exact (RegionalRelation.related_iff_tree_path hACA hr0 hr sys.tree x z).mp
      (hxy'.trans hACA hr sys.tree sys.signed_invariant sys.coherent sys.returns sys.nonsensitive hyz')
  have hprox (x y : CodedWord M S r) (hxy : RegionalRelation.Related hACA sys.tree x y) :
      RegionalRelation.PositiveProximal hACA x y :=
    hxy.positiveProximal hACA hr sys.tree sys.signed_invariant sys.coherent sys.returns sys.nonsensitive
  obtain ⟨ell, hell, hell_spec⟩ := RelationModuli.exists_triple_composition_modulus
    hACA hr0 hr sys.tree R hpad htrans
  obtain ⟨e, he, he_spec⟩ := RelationModuli.exists_signed_shift_modulus
    hACA hr0 hr sys.tree sys.signed_invariant sys.coherent hprox
  obtain ⟨t, ht, hcontrol⟩ := ReferenceControl.exists_of_moduli hACA hr0
    (SignedWords.positiveShift hACA.1.1.1) sys.tree R sys.invariant sys.dense
    hpad hdiag hsym ell e hell he (fun s ↦ (he_spec s).1)
    (fun s ↦ (hell_spec s).2) (fun s n x y hx hy hxy ↦ by
      simpa only [SignedWords.shift, ReindexAction.act_zero] using
        (he_spec s).2 x y hx hy hxy n 0)
  exact sys.exists_joint_returns_of_control hr0 hr t ht hcontrol

end MinimalSignedSourceSystem

end BoundedHindman
