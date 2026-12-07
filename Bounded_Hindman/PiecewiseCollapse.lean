import Bounded_Hindman.PSSampling
import Bounded_Hindman.CollapseCore

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem piecewise_collapse_local (hACA : ModelsACA0 M S) {K : M}
    (hK : (2 : M) ≤ exp2 K) (T : WordTree M S (2 : M) K)
    (hT : T.UnboundedLengths) (hinv : T.ForwardInvariant hACA ReindexAction.oneSidedShift)
    (hdense : T.DenseOrbits hACA ReindexAction.oneSidedShift)
    (p : M) (hp : T.Live p) (E : Set M) (hE : E ∈ S) (R L : M)
    (hcover : ForwardCover E R) (β : CodedWord M S (2 : M))
    (hcollapse : ∀ w : CodedWord M S (2 : M), T.HasPath w → NodeAgrees K p w →
      ∀ n ∈ E, ∀ x : M, 0 < x → x ≤ L → w (n + x) = β x) :
    ∃ q : M, ∃ D : Set M, T.Live q ∧ L < mUnpair1 q ∧ D ∈ S ∧
      (∀ n ∈ D, 0 < n) ∧
      (∀ b : M, ∃ n : M, b < n ∧ n ≤ b + (R + 1) ∧ n ∈ D) ∧
      ∀ w : CodedWord M S (2 : M), T.HasPath w → NodeAgrees K q w →
        ∀ n ∈ D, ∀ x : M, 0 < x → x ≤ L → w (n + x) = β x := by
  obtain ⟨d⟩ := PSSampling.exists_data hACA (T.cylinder hACA p) E hE R L hcover β
    (fun w hw ↦ by
      have hw' := (T.hasPath_cylinder_iff hACA p w).mp hw
      exact hcollapse w hw'.1 hw'.2)
  obtain ⟨q, hq, hL, hblock⟩ := local_collapse_from_samples hACA hK T hT hinv hdense p hp
    d.blockStart d.imageFamily
    (sampleImageFamily_hasPath_iff hACA hK (T.cylinder hACA p) d.blockStart d.blockStart_coded)
    d.language d.language_mem d.language_cofinal d.times β L d.collapse
  exact ⟨q, d.times, hq, hL, d.times_mem, d.times_positive, d.times_syndetic, hblock⟩

namespace Direct

theorem local_syndetic_agreement (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (hNo : ¬ HasOrdinarySolution S c) (L : M) :
    ∃ p R : M, ∃ D : Set M, (base hACA c hc).Live p ∧ L < mUnpair1 p ∧ D ∈ S ∧
      (∀ n ∈ D, 0 < n) ∧ 0 < R ∧
      (∀ b : M, ∃ n : M, b < n ∧ n ≤ b + R ∧ n ∈ D) ∧
      ∀ f g : CodedWord M S (2 : M),
        (base hACA c hc).HasPath f → NodeAgrees 1 p f →
        (base hACA c hc).HasPath g → NodeAgrees 1 p g →
        ∀ n ∈ D, ∀ x : M, 0 < x → x ≤ L → f (n + x) = g (n + x) := by
  obtain ⟨p, β, E, R, hp, hE, _, _, hcover, hcommon⟩ := common_patch hACA c hc hNo L
  obtain ⟨q, D, hq, hL, hD, hDpos, hDsyn, hblock⟩ :=
    piecewise_collapse_local hACA (by simp) (base hACA c hc)
      (base_unbounded hACA c hc) (base_invariant hACA c hc) (base_dense hACA c hc)
      p hp E hE R L hcover β
      (fun w hw hpw n hn x hx hxL ↦ (hcommon w hw hpw n hn x hx hxL).2)
  refine ⟨q, R + 1, D, hq, hL, hD, hDpos,
    lt_of_le_of_lt zero_le (ExpArith.lt_add_one R), hDsyn, ?_⟩
  intro f g hf hpf hg hpg n hn x hx hxL
  exact (hblock f hf hpf n hn x hx hxL).trans (hblock g hg hpg n hn x hx hxL).symm

end Direct

end BoundedHindman
