import Bounded_Hindman.DynamicalCompactness
import Bounded_Hindman.ImageFamilies

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace ReindexAction

theorem exists_finite_forward_cylinder_cover (D : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r K : M} (hr : r ≤ exp2 K)
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA D) (hdense : T.DenseOrbits hACA D)
    (hret : T.UniformCylinderReturns hACA D) {p : M} (hp : T.Live p) :
    ∃ Q : M, 0 < Q ∧ ∀ w : CodedWord M S r, T.HasPath w →
      ∃ t : M, t ≤ Q ∧ ∃ v : CodedWord M S r,
        (T.cylinder hACA p).HasPath v ∧ D.act hACA t v = w := by
  obtain ⟨z₀, hz₀, hpz₀⟩ := T.exists_path_of_live hACA hp
  obtain ⟨Q, hQ, hhit⟩ := hret p hp.1 ⟨z₀, hz₀, hpz₀⟩
  refine ⟨Q, hQ, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, hzw⟩ := D.act_time_surjective_on_tree hACA hr T hT hinv hdense Q w hw
  obtain ⟨j, _, hj, hpj⟩ := hhit z hz 0
  have hjQ : j ≤ Q := by simpa only [zero_add] using hj
  refine ⟨subM Q j, subM_le Q j, D.act hACA j z,
    (T.hasPath_cylinder_iff hACA p (D.act hACA j z)).mpr ⟨hinv z hz j, hpj⟩, ?_⟩
  rw [← D.act_add, subM_add_cancel hjQ]
  exact hzw

theorem translated_finite_cover (D : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r K : M} (hr : r ≤ exp2 K)
    (T V : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA D) (hdense : T.DenseOrbits hACA D)
    (Q : M)
    (hcover : ∀ w : CodedWord M S r, T.HasPath w →
      ∃ j : M, j ≤ Q ∧ ∃ v : CodedWord M S r, V.HasPath v ∧ D.act hACA j v = w)
    (t : M) (w : CodedWord M S r) (hw : T.HasPath w) :
    ∃ j : M, j ≤ Q ∧ ∃ v : CodedWord M S r,
      ((D.atTime t).imageTree hACA V).HasPath v ∧ D.act hACA j v = w := by
  obtain ⟨z, hz, hzw⟩ := D.act_time_surjective_on_tree hACA hr T hT hinv hdense t w hw
  obtain ⟨j, hj, v, hv, hvz⟩ := hcover z hz
  refine ⟨j, hj, D.act hACA t v, ?_, ?_⟩
  · rw [← D.atTime_act]
    exact (D.atTime t).image_hasPath_of_map hACA hr V hv
  · calc
      D.act hACA j (D.act hACA t v) = D.act hACA (j + t) v := (D.act_add hACA j t v).symm
      _ = D.act hACA (t + j) v := by rw [add_comm j t]
      _ = D.act hACA t (D.act hACA j v) := D.act_add hACA t j v
      _ = D.act hACA t z := congrArg (D.act hACA t) hvz
      _ = w := hzw

end ReindexAction

end BoundedHindman
