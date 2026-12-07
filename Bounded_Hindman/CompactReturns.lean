import Bounded_Hindman.ReindexDynamics
import Bounded_Hindman.TreeCompactness

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace ReindexAction

variable (D : ReindexAction M S)

def AvoidCylinderNode {r K : M} (T : WordTree M S r K) (p q : M) : Prop :=
  q ∈ T.nodes ∧ ∀ t ≤ mUnpair1 q,
    D.bound t (mUnpair1 p) ≤ mUnpair1 q → ¬ D.FiniteHit K q p t

theorem avoidCylinderNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ D.AvoidCylinderNode T (v 0) (v 1)) := by
  have hpl : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 0)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 0)
  have hql : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hbound := D.bound_comp_arith (ArithFunction.var (2 : Fin 3)) hpl
  have hhit := (D.finiteHit_arith hI0 K).reindex ![(1 : Fin 3), 0, 2]
  exact ((ArithDefinable.mem T.coded (1 : Fin 2)).and
    (((ArithFunction.var 2).le hql).imp ((hbound.le hql).imp hhit.not)).all).congr
      (fun v ↦ by simp [AvoidCylinderNode, Fin.snoc])

noncomputable def avoidCylinderTree (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) : WordTree M S r K where
  nodes := {q | D.AvoidCylinderNode T p q}
  coded := ((D.avoidCylinderNode_arith hACA.1.1.1 T).comp
    ![(fun _ : Fin 1 → M ↦ p), (fun v : Fin 1 → M ↦ v 0)]
    (fun i ↦ by fin_cases i; exact ArithFunction.const p; exact ArithFunction.var 0)).comprehension hACA
  valid := fun q hq ↦ T.valid q hq.1
  prefix_closed := by
    intro q q' hq hq' hpre
    refine ⟨T.prefix_closed q q' hq hq'.1 hpre, fun t ht hb hhit ↦ ?_⟩
    apply hq'.2 t (ht.trans hpre.1) (hb.trans hpre.1)
    intro i hi
    exact (hpre.2 (D.idx t i) ((D.idx_lt_bound t _ i hi).trans_le hb)).symm.trans (hhit i hi)

theorem avoidCylinder_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M) (w : CodedWord M S r) :
    (D.avoidCylinderTree hACA T p).HasPath w ↔
      T.HasPath w ∧ ∀ t : M, ¬ NodeAgrees K p (D.act hACA t w) := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, fun t hpw ↦ ?_⟩
    · obtain ⟨c, hc, hcT, _⟩ := hw n
      exact ⟨c, hc, hcT⟩
    · let n := max t (D.bound t (mUnpair1 p))
      obtain ⟨c, hc, _, hcA⟩ := hw n
      have ht : t ≤ mUnpair1 (mPair n c) := by
        rw [mUnpair1_mPair hI0]
        exact le_max_left _ _
      have hb : D.bound t (mUnpair1 p) ≤ mUnpair1 (mPair n c) := by
        rw [mUnpair1_mPair hI0]
        exact le_max_right _ _
      apply hcA t ht hb
      exact (D.finiteHit_iff_nodeAgrees hACA
        ((nodeAgrees_pair_iff hI0 w).mpr hc.2) hb).mpr hpw
  · rintro ⟨hw, havoid⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, fun t _ hb hhit ↦ ?_⟩
    exact havoid t ((D.finiteHit_iff_nodeAgrees hACA
      ((nodeAgrees_pair_iff hI0 w).mpr hc.2) hb).mp hhit)

theorem uniform_returns_of_dense (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hinv : T.ForwardInvariant hACA D)
    (hdense : T.DenseOrbits hACA D) : T.UniformCylinderReturns hACA D := by
  classical
  intro p _ hmeet
  obtain ⟨z, hz, hpz⟩ := hmeet
  have hno : ¬ (D.avoidCylinderTree hACA T p).UnboundedLengths := by
    intro hU
    obtain ⟨w, hw⟩ := (D.avoidCylinderTree hACA T p).hasPath_of_unbounded hACA hU
    have hw' := (D.avoidCylinder_hasPath_iff hACA T p w).mp hw
    obtain ⟨t, ht⟩ := hdense w hw'.1 z hz (mUnpair1 p)
    exact hw'.2 t (fun i hi ↦ (hpz i hi).trans (ht i hi).symm)
  obtain ⟨d, hd⟩ : ∃ d : M, ∀ q : M, D.AvoidCylinderNode T p q → mUnpair1 q < d := by
    by_contra hn
    apply hno
    intro n
    by_contra hnone
    exact hn ⟨n, fun q hq ↦ not_le.mp (fun hnq ↦ hnone ⟨q, hq, hnq⟩)⟩
  have hfirst (w : CodedWord M S r) (hw : T.HasPath w) :
      ∃ t : M, t ≤ d ∧ NodeAgrees K p (D.act hACA t w) := by
    by_contra hn
    obtain ⟨c, hc, hcT⟩ := hw d
    have hnode : D.AvoidCylinderNode T p (mPair d c) := by
      refine ⟨hcT, fun t ht hb hhit ↦ ?_⟩
      rw [mUnpair1_mPair hACA.1.1.1] at ht
      apply hn
      exact ⟨t, ht, (D.finiteHit_iff_nodeAgrees hACA
        ((nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2) hb).mp hhit⟩
    have hbad := hd _ hnode
    rw [mUnpair1_mPair hACA.1.1.1] at hbad
    exact (lt_irrefl d) hbad
  refine ⟨d + 1, lt_of_le_of_lt zero_le (ExpArith.lt_add_one d), fun w hw B ↦ ?_⟩
  obtain ⟨t, ht, hhit⟩ := hfirst (D.act hACA (B + 1) w) (hinv w hw (B + 1))
  refine ⟨B + 1 + t, (ExpArith.lt_add_one B).trans_le le_self_add, ?_, ?_⟩
  · calc
      B + 1 + t ≤ B + 1 + d := add_le_add le_rfl ht
      _ = B + (d + 1) := by ring
  · simpa only [← D.act_add, add_comm t (B + 1)] using hhit

end ReindexAction

end BoundedHindman
