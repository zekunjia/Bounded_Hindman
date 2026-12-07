import Bounded_Hindman.DynamicalCompactness
import Bounded_Hindman.CodedProducts

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace CodedWordFamily

theorem agrees_arith (hI0 : ModelsISigma 0 M S) {r : M}
    (F : CodedWordFamily M S r) (w : CodedWord M S r) {n : ℕ}
    {a L : (Fin n → M) → M} (ha : ArithFunction S a) (hL : ArithFunction S L) :
    ArithDefinable S (fun v ↦ WordAgree (F (a v)) w (L v)) := by
  have hi : ArithFunction S (fun v : Fin (n + 1) → M ↦ v (Fin.last n)) :=
    ArithFunction.var _
  have hleft := F.eval_arith (ha.reindex Fin.castSucc) hi
  have hright := (ArithFunction.of_isCodedFun hI0 w.coded).reindex
    (fun _ ↦ Fin.last n)
  exact ((hi.lt (hL.reindex Fin.castSucc)).imp (hleft.eq hright)).all.congr (fun v ↦ by
    simp only [WordAgree, Fin.snoc_comp_castSucc, Function.comp_apply, Fin.snoc_last])

noncomputable def reindex (hACA : ModelsACA0 M S) {r : M}
    (F : CodedWordFamily M S r) (a : M → M) (ha : IsCodedFun M S a) :
    CodedWordFamily M S r where
  word := fun i ↦ F (a i)
  arith := F.eval_arith
    ((ArithFunction.of_isCodedFun hACA.1.1.1 ha).reindex (fun _ ↦ 0))
    (ArithFunction.var 1)

theorem exists_match_times (hACA : ModelsACA0 M S) {r : M}
    (F : CodedWordFamily M S r) (w : CodedWord M S r) (hw : F.CofinalLimit w)
    (L : M → M) (hL : ArithFunction S (fun v : Fin 1 → M ↦ L (v 0))) :
    ∃ a : M → M, IsCodedFun M S a ∧ ∀ j : M,
      j < a j ∧ WordAgree (F (a j)) w (L j) := by
  have hR : ArithDefinable S (fun v : Fin 2 → M ↦
      v 0 < v 1 ∧ WordAgree (F (v 1)) w (L (v 0))) :=
    ((ArithFunction.var 0).lt (ArithFunction.var 1)).and
      (F.agrees_arith hACA.1.1.1 w (ArithFunction.var 1) (hL.reindex (fun _ ↦ 0)))
  exact hR.exists_coded_choice hACA (fun j ↦ hw (L j) j)

end CodedWordFamily

namespace ReindexAction

variable (D : ReindexAction M S)

theorem closed_invariant_contains (hACA : ModelsACA0 M S) {r K : M}
    (T U : WordTree M S r K) (hU : U.UnboundedLengths)
    (hsub : ∀ w : CodedWord M S r, U.HasPath w → T.HasPath w)
    (hinv : U.ForwardInvariant hACA D) (hdense : T.DenseOrbits hACA D) :
    ∀ w : CodedWord M S r, T.HasPath w → U.HasPath w := by
  obtain ⟨v, hv⟩ := U.hasPath_of_unbounded hACA hU
  intro w hw n
  obtain ⟨t, ht⟩ := hdense v (hsub v hv) w hw n
  obtain ⟨c, hc, hcU⟩ := hinv v hv t n
  exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (ht i hi)⟩, hcU⟩

theorem joining_fiber_second (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T Y : WordTree M S r K)
    (hY : Y.UnboundedLengths)
    (hsub : ∀ z : CodedWord M S r, Y.HasPath z → (T.product hACA T).HasPath z)
    (hYi : Y.ForwardInvariant hACA (ReindexAction.rowProduct hACA.1.1.1 D D))
    (hdense : T.DenseOrbits hACA D) (w : CodedWord M S r) (hw : T.HasPath w) :
    ∃ z : CodedWord M S r, T.HasPath z ∧ Y.HasPath (CodedWord.pair hACA hr0 z w) := by
  let P := CodedReindexMap.row hACA.1.1.1 (1 : M)
  let U := P.imageTree hACA Y
  have hU : U.UnboundedLengths := (P.image_unbounded_iff hACA hr Y).mpr hY
  have hUsub (v : CodedWord M S r) (hv : U.HasPath v) : T.HasPath v := by
    obtain ⟨z, hz, rfl⟩ := P.exists_preimage_of_image_hasPath hACA Y hv
    exact ((T.product_hasPath_iff hACA hr T z).mp (hsub z hz)).2.2
  have hUi : U.ForwardInvariant hACA D := P.image_forwardInvariant hACA hr Y
    (CodedReindexMap.row_one_semiconjugates hACA.1.1.1 D D) hYi
  have hwU := D.closed_invariant_contains hACA T U hU hUsub hUi hdense w hw
  obtain ⟨z, hz, hzw⟩ := P.exists_preimage_of_image_hasPath hACA Y hwU
  have hzp := (T.product_hasPath_iff hACA hr T z).mp (hsub z hz)
  refine ⟨z.row hACA 0, hzp.2.1, ?_⟩
  have heq := CodedWord.pair_rows hACA hr0 z hzp.1
  change z.row hACA 1 = w at hzw
  rw [hzw] at heq
  exact heq.symm ▸ hz

noncomputable def pairOrbitTree (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (d w : CodedWord M S r) : WordTree M S r K :=
  ((ReindexAction.rowProduct hACA.1.1.1 D D).orbitFamily hACA
    (CodedWord.pair hACA hr0 d w)).cofinalTree hACA

def JointCofinal (hACA : ModelsACA0 M S) {r : M}
    (d w x y : CodedWord M S r) : Prop :=
  ∀ n B : M, ∃ t : M, B < t ∧
    WordAgree (D.act hACA t d) x n ∧ WordAgree (D.act hACA t w) y n

theorem pairOrbitTree_pair_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (d w x y : CodedWord M S r) :
    (D.pairOrbitTree hACA (K := K) hr0 d w).HasPath (CodedWord.pair hACA hr0 x y) ↔
      D.JointCofinal hACA d w x y := by
  rw [pairOrbitTree, CodedWordFamily.cofinalTree_hasPath_iff hACA hr]
  constructor
  · intro h n B
    obtain ⟨t, ht, hagree⟩ := h (rowBound 0 n + rowBound 1 n) B
    have h0 := CodedWord.row_agree hACA 0 (hagree.mono (le_self_add))
    have h1 := CodedWord.row_agree hACA 1 (hagree.mono (le_add_self))
    refine ⟨t, ht, ?_, ?_⟩
    · simpa only [orbitFamily, ReindexAction.rowProduct_row_zero, CodedWord.row_pair_zero] using h0
    · simpa only [orbitFamily, ReindexAction.rowProduct_row_one, CodedWord.row_pair_one] using h1
  · intro h n B
    obtain ⟨t, ht, h0, h1⟩ := h n B
    refine ⟨t, ht, ?_⟩
    change WordAgree ((ReindexAction.rowProduct hACA.1.1.1 D D).act hACA t
      (CodedWord.pair hACA hr0 d w)) (CodedWord.pair hACA hr0 x y) n
    rw [ReindexAction.rowProduct_act]
    exact CodedWord.pair_agree hACA hr0 h0 h1

theorem pairOrbitTree_invariant (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (d w : CodedWord M S r) :
    (D.pairOrbitTree hACA (K := K) hr0 d w).ForwardInvariant hACA
      (ReindexAction.rowProduct hACA.1.1.1 D D) :=
  (ReindexAction.rowProduct hACA.1.1.1 D D).orbit_cofinal_invariant hACA hr
    (CodedWord.pair hACA hr0 d w)

theorem exists_joint_cluster (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hinv : T.ForwardInvariant hACA D) (d x w : CodedWord M S r) (hw : T.HasPath w)
    (a : M → M) (ha : IsCodedFun M S a) (hgt : ∀ j : M, j < a j)
    (hfirst : ∀ j : M, WordAgree (D.act hACA (a j) d) x j) :
    ∃ v : CodedWord M S r, T.HasPath v ∧
      ((D.orbitFamily hACA w).reindex hACA a ha).CofinalLimit v ∧
      D.JointCofinal hACA d w x v := by
  let F := (D.orbitFamily hACA w).reindex hACA a ha
  obtain ⟨v, hv⟩ := F.exists_cofinal_limit hACA hr
  refine ⟨v, F.hasPath_of_cofinalLimit T hv (fun j ↦ hinv w hw (a j)), hv, ?_⟩
  intro n B
  obtain ⟨j, hj, hsecond⟩ := hv n (max n B)
  have hnj : n ≤ j := (le_max_left _ _).trans hj.le
  have hBj : B < j := (le_max_right _ _).trans_lt hj
  exact ⟨a j, hBj.trans (hgt j), (hfirst j).mono hnj, hsecond⟩

theorem source_lifts_to_pair_orbit (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hinv : T.ForwardInvariant hACA D) (d x w : CodedWord M S r)
    (hw : T.HasPath w) (hsource : (D.orbitFamily hACA d).CofinalLimit x) :
    ∃ v : CodedWord M S r, T.HasPath v ∧
      (D.pairOrbitTree hACA (K := K) hr0 d w).HasPath (CodedWord.pair hACA hr0 x v) := by
  obtain ⟨a, ha, hmatch⟩ := (D.orbitFamily hACA d).exists_match_times hACA x hsource
    id (ArithFunction.var 0)
  obtain ⟨v, hv, _, hcof⟩ := D.exists_joint_cluster hACA hr T hinv d x w hw a ha
    (fun j ↦ (hmatch j).1) (fun j ↦ (hmatch j).2)
  exact ⟨v, hv, (D.pairOrbitTree_pair_iff hACA hr0 hr d w x v).mpr hcof⟩

theorem exists_reference_joining_point (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hinv : T.ForwardInvariant hACA D) (hdense : T.DenseOrbits hACA D)
    (d w : CodedWord M S r) (hw : T.HasPath w)
    (hsources : ∀ z : CodedWord M S r, T.HasPath z →
      (D.orbitFamily hACA d).CofinalLimit z) :
    ∃ z : CodedWord M S r, T.HasPath z ∧ D.JointCofinal hACA d w z w := by
  let Ω := D.pairOrbitTree hACA (K := K) hr0 d w
  let E := Ω.inter hACA.1 (T.product hACA T)
  let Δ := ReindexAction.rowProduct hACA.1.1.1 D D
  obtain ⟨v, hv, hpairΩ⟩ := D.source_lifts_to_pair_orbit hACA hr0 hr T hinv d w w hw (hsources w hw)
  have hpairE : E.HasPath (CodedWord.pair hACA hr0 w v) :=
    (Ω.hasPath_inter_iff hACA.1 (T.product hACA T) _).mpr
      ⟨hpairΩ, (T.product_pair_hasPath_iff hACA hr0 hr T w v).mpr ⟨hw, hv⟩⟩
  have hE : E.UnboundedLengths := E.unbounded_of_hasPath hACA.1.1.1 hpairE
  have hEi : E.ForwardInvariant hACA Δ := by
    intro z hz t
    have hz' := (Ω.hasPath_inter_iff hACA.1 (T.product hACA T) z).mp hz
    exact (Ω.hasPath_inter_iff hACA.1 (T.product hACA T) _).mpr
      ⟨D.pairOrbitTree_invariant hACA hr0 hr d w z hz'.1 t,
        T.product_forwardInvariant hACA hr T D D hinv hinv z hz'.2 t⟩
  obtain ⟨Y, hY, hYE, hYi, _, _⟩ := Δ.exists_minimal_subsystem hACA hr E hE hEi
  have hYprod (z : CodedWord M S r) (hz : Y.HasPath z) : (T.product hACA T).HasPath z :=
    ((Ω.hasPath_inter_iff hACA.1 (T.product hACA T) z).mp (hYE z hz)).2
  obtain ⟨z, hz, hzw⟩ := D.joining_fiber_second hACA hr0 hr T Y hY hYprod hYi hdense w hw
  have hΩ := ((Ω.hasPath_inter_iff hACA.1 (T.product hACA T) _).mp
    (hYE _ hzw)).1
  exact ⟨z, hz, (D.pairOrbitTree_pair_iff hACA hr0 hr d w z w).mp hΩ⟩

theorem JointCofinal.exists_return_times (hACA : ModelsACA0 M S) {r : M}
    {d w x y : CodedWord M S r} (h : D.JointCofinal hACA d w x y)
    (L : M → M) (hL : ArithFunction S (fun v : Fin 1 → M ↦ L (v 0))) :
    ∃ a : M → M, IsCodedFun M S a ∧ ∀ j : M, j < a j ∧
      WordAgree (D.act hACA (a j) d) x j ∧ WordAgree (D.act hACA (a j) w) y (L j) := by
  have hR : ArithDefinable S (fun v : Fin 2 → M ↦ v 0 < v 1 ∧
      WordAgree (D.act hACA (v 1) d) x (v 0) ∧
      WordAgree (D.act hACA (v 1) w) y (L (v 0))) :=
    ((ArithFunction.var 0).lt (ArithFunction.var 1)).and
      (((D.orbitFamily hACA d).agrees_arith hACA.1.1.1 x (ArithFunction.var 1)
        (ArithFunction.var 0)).and
        ((D.orbitFamily hACA w).agrees_arith hACA.1.1.1 y (ArithFunction.var 1)
          (hL.reindex (fun _ ↦ 0))))
  apply ArithDefinable.exists_coded_choice
    (R := fun j a ↦ j < a ∧ WordAgree (D.act hACA a d) x j ∧
      WordAgree (D.act hACA a w) y (L j)) hR hACA
  intro j
  obtain ⟨a, ha, hfirst, hsecond⟩ := h (max j (L j)) j
  exact ⟨a, ha, hfirst.mono (le_max_left _ _), hsecond.mono (le_max_right _ _)⟩

end ReindexAction

end BoundedHindman
