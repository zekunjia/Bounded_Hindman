import Bounded_Hindman.CodedJoinings
import Bounded_Hindman.ReturnTest
import Bounded_Hindman.RelationCompactness

namespace BoundedHindman.ReturnClass

open ExpArith ReindexAction CodedWord

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def Minimal (h : ModelsACA0 M S) (A : ReindexAction M S) (v : CodedWord M S 3) : Prop :=
  ∃ T : WordTree M S 3 2, T.HasPath v ∧ T.ForwardInvariant h A ∧ T.UniformCylinderReturns h A

variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "Tree" => WordTree M S 3 2
local notation "P" => CodedWord.pair h three_pos
noncomputable abbrev productAction (A B : ReindexAction M S) :=
  ReindexAction.rowProduct h.1.1.1 A B

local notation "prod" => productAction h

theorem unpair_agree {u v x y : W} {n : M}
    (ha : WordAgree (P u v) (P x y) (WordTree.pairWindow n)) :
    WordAgree u x n ∧ WordAgree v y n := by
  simpa only [row_pair_zero, row_pair_one] using WordTree.agree_two_rows h (s := n) ha

theorem join (A B : ReindexAction M S) (T : Tree)
    (hi : T.ForwardInvariant h A) (w : W) (hw : T.HasPath w)
    (u : W) (hu : (A.orbitFamily h u).CofinalLimit w)
    (v : W) (hv : Minimal h B v) :
    ∃ (J : Tree) (x : W), J.HasPath (P x v) ∧
      J.ForwardInvariant h (prod A B) ∧ J.UniformCylinderReturns h (prod A B) ∧
      (∀ z, J.HasPath z → T.HasPath (z.row h 0)) ∧
      ∀ z, J.HasPath z → ((prod A B).orbitFamily h (P u v)).CofinalLimit z := by
  obtain ⟨U,hv,hUi,hUr⟩ := hv
  let Δ := prod A B
  let F := Δ.orbitFamily h (P u v)
  let Ω : Tree := F.cofinalTree h
  let E := Ω.inter h.1 (T.product h U)
  obtain ⟨a,ha,hmatch⟩ := (A.orbitFamily h u).exists_match_times h w hu id (.var 0)
  let G := (B.orbitFamily h v).reindex h a ha
  obtain ⟨y,hy⟩ := G.exists_cofinal_limit h three_width
  have hyU := G.hasPath_of_cofinalLimit U hy (fun j ↦ hUi v hv (a j))
  have hpair : Ω.HasPath (P w y) := by
    apply (F.cofinalTree_hasPath_iff h three_width _).mpr
    intro n b
    obtain ⟨j,hj,hj'⟩ := hy n (n+b)
    refine ⟨a j, (lt_of_le_of_lt le_add_self hj).trans (hmatch j).1, ?_⟩
    change WordAgree ((prod A B).act h (a j) (P u v)) (P w y) n
    rw [rowProduct_act]
    exact pair_agree h three_pos
      ((hmatch j).2.mono (le_trans le_self_add hj.le)) hj'
  have he : E.HasPath (P w y) :=
    (Ω.hasPath_inter_iff h.1 (T.product h U) _).mpr
      ⟨hpair, (T.product_pair_hasPath_iff h three_pos three_width U w y).mpr ⟨hw,hyU⟩⟩
  have hei : E.ForwardInvariant h Δ := by
    intro z hz n
    have h' := (Ω.hasPath_inter_iff h.1 (T.product h U) _).mp hz
    exact (Ω.hasPath_inter_iff h.1 (T.product h U) _).mpr
      ⟨Δ.orbit_cofinal_invariant h three_width (P u v) z h'.1 n,
      T.product_forwardInvariant h three_width U A B hi hUi z h'.2 n⟩
  obtain ⟨J,hJ,hsub,hJi,hJr,_⟩ :=
    Δ.exists_minimal_subsystem h three_width E (E.unbounded_of_hasPath h.1.1.1 he) hei
  have hprod (z : W) (hz : J.HasPath z) :=
    (T.product_hasPath_iff h three_width U z).mp
      ((Ω.hasPath_inter_iff h.1 (T.product h U) z).mp (hsub z hz)).2
  let π := CodedReindexMap.row h.1.1.1 1
  let I := π.imageTree h J
  have hI : I.UnboundedLengths := (π.image_unbounded_iff h three_width J).mpr hJ
  have hIs (r : W) (hr : I.HasPath r) : U.HasPath r := by
    obtain ⟨z,hz,rfl⟩ := π.exists_preimage_of_image_hasPath h J hr
    exact (hprod z hz).2.2
  have hIi : I.ForwardInvariant h B := π.image_forwardInvariant h three_width J
      (CodedReindexMap.row_one_semiconjugates h.1.1.1 A B) hJi
  have hIv := B.closed_invariant_contains h U I hI hIs hIi
    (hUr.denseOrbits h three_width U B) v hv
  obtain ⟨z,hz,hzv⟩ := π.exists_preimage_of_image_hasPath h J hIv
  have hpair' := pair_rows h three_pos z (hprod z hz).1
  change z.row h 1 = v at hzv
  rw [hzv] at hpair'
  refine ⟨J, z.row h 0, hpair'.symm ▸ hz, hJi, hJr, fun r hr ↦ (hprod r hr).2.1, ?_⟩
  intro r hr
  exact (F.cofinalTree_hasPath_iff h three_width _).mp
    ((Ω.hasPath_inter_iff h.1 (T.product h U) r).mp (hsub r hr)).1

end BoundedHindman.ReturnClass
