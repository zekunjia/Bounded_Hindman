import Bounded_Hindman.ReferenceControl
import Bounded_Hindman.ProximalDiagonal

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace ReferenceControl

theorem exists_related_joint_cluster (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (D : ReindexAction M S)
    (T R : WordTree M S r K) (hinv : T.ForwardInvariant hACA D)
    (hpad : ∀ u : CodedWord M S r, R.HasPath u → u.PairPadded)
    (d w z : CodedWord M S r) (hw : T.HasPath w) (hz : T.HasPath z)
    (hjoint : D.JointCofinal hACA d w z w)
    (t : M → M) (ht : IsCodedFun M S t) (hcontrol : ReferenceControl hACA hr0 D T R t) :
    ∃ v : CodedWord M S r, T.HasPath v ∧
      R.HasPath (CodedWord.pair hACA hr0 z v) ∧ D.JointCofinal hACA d z z v := by
  obtain ⟨a, ha, htimes⟩ := ReindexAction.JointCofinal.exists_return_times D hACA hjoint t
    (ArithFunction.of_isCodedFun hACA.1.1.1 ht)
  obtain ⟨v, hv, hlim, hsource⟩ := D.exists_joint_cluster hACA hr T hinv d z z hz a ha
    (fun j ↦ (htimes j).1) (fun j ↦ (htimes j).2.1)
  have hnear (j : M) : R.PairNear hACA j
      (CodedWord.pair hACA hr0 z (D.act hACA (a j) z)) :=
    hcontrol j w z hw hz (a j) (htimes j).2.2
  have hnearLimit (s : M) : R.PairNear hACA s (CodedWord.pair hACA hr0 z v) := by
    obtain ⟨j, hj, hagree⟩ := hlim s s
    obtain ⟨u, hu, h0, h1⟩ := R.pairNear_mono hACA hj.le (hnear j)
    refine ⟨u, hu, ?_, ?_⟩
    · simpa only [CodedWord.row_pair_zero] using h0
    · have h1' : WordAgree (u.row hACA 1) (D.act hACA (a j) z) s := by
        simpa only [CodedWord.row_pair_one] using h1
      have hagree' : WordAgree (D.act hACA (a j) z) v s := hagree
      simpa only [CodedWord.row_pair_one] using h1'.trans hagree'
  have hR : R.HasPath (CodedWord.pair hACA hr0 z v) :=
    (R.forall_pairNear_iff_hasPath hACA hr0 hpad _
      (CodedWord.pair_padded hACA hr0 z v)).mp hnearLimit
  exact ⟨v, hv, hR, hsource⟩

end ReferenceControl

theorem exists_joint_cofinal_of_reference_control (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA (SignedWords.positiveShift hACA.1.1.1))
    (hdense : T.DenseOrbits hACA (SignedWords.positiveShift hACA.1.1.1))
    (d : CodedWord M S r)
    (hsources : ∀ z : CodedWord M S r, T.HasPath z →
      ((SignedWords.positiveShift hACA.1.1.1).orbitFamily hACA d).CofinalLimit z)
    (R : WordTree M S r K)
    (hRsub : ∀ u : CodedWord M S r, R.HasPath u → (T.product hACA T).HasPath u)
    (hRi : R.ForwardInvariant hACA (ReindexAction.rowProduct hACA.1.1.1
      (SignedWords.positiveShift hACA.1.1.1) (SignedWords.positiveShift hACA.1.1.1)))
    (hprox : ∀ u : CodedWord M S r, R.HasPath u →
      RegionalRelation.PositiveProximal hACA (u.row hACA 0) (u.row hACA 1))
    (t : M → M) (ht : IsCodedFun M S t)
    (hcontrol : ReferenceControl hACA hr0 (SignedWords.positiveShift hACA.1.1.1) T R t) :
    ∃ z : CodedWord M S r, T.HasPath z ∧
      (SignedWords.positiveShift hACA.1.1.1).JointCofinal hACA d z z z := by
  let D := SignedWords.positiveShift hACA.1.1.1
  let Δ := ReindexAction.rowProduct hACA.1.1.1 D D
  obtain ⟨w, hw⟩ := T.hasPath_of_unbounded hACA hT
  obtain ⟨z, hz, hzw⟩ := D.exists_reference_joining_point hACA hr0 hr T hinv hdense d w hw hsources
  have hpad (u : CodedWord M S r) (hu : R.HasPath u) : u.PairPadded :=
    ((T.product_hasPath_iff hACA hr T u).mp (hRsub u hu)).1
  obtain ⟨v, _, hRzv, hcof⟩ := ReferenceControl.exists_related_joint_cluster hACA hr0 hr D T R
    hinv hpad d w z hw hz hzw t ht hcontrol
  let Ω := D.pairOrbitTree hACA (K := K) hr0 d z
  let E := Ω.inter hACA.1 R
  have hpΩ : Ω.HasPath (CodedWord.pair hACA hr0 z v) :=
    (D.pairOrbitTree_pair_iff hACA hr0 hr d z z v).mpr hcof
  have hpE : E.HasPath (CodedWord.pair hACA hr0 z v) :=
    (Ω.hasPath_inter_iff hACA.1 R _).mpr ⟨hpΩ, hRzv⟩
  have hE : E.UnboundedLengths := E.unbounded_of_hasPath hACA.1.1.1 hpE
  have hEi : E.ForwardInvariant hACA Δ := by
    intro u hu n
    have hu' := (Ω.hasPath_inter_iff hACA.1 R u).mp hu
    exact (Ω.hasPath_inter_iff hACA.1 R _).mpr
      ⟨D.pairOrbitTree_invariant hACA hr0 hr d z u hu'.1 n, hRi u hu'.2 n⟩
  obtain ⟨Z, hZ, hZE, hZi, hZret, _⟩ := Δ.exists_minimal_subsystem hACA hr E hE hEi
  have hZR (u : CodedWord M S r) (hu : Z.HasPath u) : R.HasPath u :=
    ((Ω.hasPath_inter_iff hACA.1 R u).mp (hZE u hu)).2
  have hZprod (u : CodedWord M S r) (hu : Z.HasPath u) : (T.product hACA T).HasPath u :=
    hRsub u (hZR u hu)
  have hZdiag := RegionalRelation.pair_tree_diagonal hACA Z hZi hZret
    (fun u hu ↦ hprox u (hZR u hu))
  obtain ⟨u, _, huz⟩ := D.joining_fiber_second hACA hr0 hr T Z hZ hZprod hZi hdense z hz
  have heq : u = z := by
    simpa only [CodedWord.row_pair_zero, CodedWord.row_pair_one] using hZdiag _ huz
  rw [heq] at huz
  have hΩzz := ((Ω.hasPath_inter_iff hACA.1 R _).mp (hZE _ huz)).1
  exact ⟨z, hz, (D.pairOrbitTree_pair_iff hACA hr0 hr d z z z).mp hΩzz⟩

end BoundedHindman
