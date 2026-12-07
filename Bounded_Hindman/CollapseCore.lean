import Bounded_Hindman.FiniteCoverLimits
import Bounded_Hindman.ShiftInterior
import Bounded_Hindman.CylinderCovers
import Bounded_Hindman.CompactReturns

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem local_collapse_from_samples (hACA : ModelsACA0 M S) {K : M}
    (hK : (2 : M) ≤ exp2 K) (T : WordTree M S (2 : M) K)
    (hT : T.UnboundedLengths) (hinv : T.ForwardInvariant hACA ReindexAction.oneSidedShift)
    (hdense : T.DenseOrbits hACA ReindexAction.oneSidedShift)
    (p : M) (hp : T.Live p) (e : M → M) (F : WordTreeFamily M S (2 : M) K)
    (hF : ∀ a : M, ∀ w : CodedWord M S (2 : M), (F a).HasPath w ↔
      ∃ v : CodedWord M S (2 : M), (T.cylinder hACA p).HasPath v ∧
        ReindexAction.oneSidedShift.act hACA (e a) v = w)
    (A : Set M) (hA : A ∈ S) (hcof : F.CofinalLanguages A)
    (D : Set M) (β : CodedWord M S (2 : M)) (L : M)
    (hcollapse : ∀ w : CodedWord M S (2 : M),
      (LanguageLimit.tree hACA F A hA hcof).HasPath w →
      ∀ n ∈ D, ∀ x : M, 0 < x → x ≤ L → w (n + x) = β x) :
    ∃ q : M, T.Live q ∧ L < mUnpair1 q ∧
      ∀ w : CodedWord M S (2 : M), T.HasPath w → NodeAgrees K q w →
        ∀ n ∈ D, ∀ x : M, 0 < x → x ≤ L → w (n + x) = β x := by
  let Δ : ReindexAction M S := ReindexAction.oneSidedShift
  let V := T.cylinder hACA p
  let B := LanguageLimit.tree hACA F A hA hcof
  have hret := Δ.uniform_returns_of_dense hACA T hinv hdense
  obtain ⟨Q, _, hcoverV⟩ := Δ.exists_finite_forward_cylinder_cover hACA hK T hT hinv hdense hret hp
  have hsub (w : CodedWord M S (2 : M)) (hw : B.HasPath w) : T.HasPath w := by
    apply LanguageLimit.path_inclusion hACA F A hA hcof T ?_ hw
    intro a v hv
    obtain ⟨z, hz, rfl⟩ := (hF a v).mp hv
    exact hinv z ((T.hasPath_cylinder_iff hACA p z).mp hz).1 (e a)
  have hcoverB (w : CodedWord M S (2 : M)) (hw : T.HasPath w) :
      ∃ t : M, ∃ v : CodedWord M S (2 : M), B.HasPath v ∧ Δ.act hACA t v = w := by
    have hcoverF (a : M) : ∃ t : M, t ≤ Q ∧ ∃ v : CodedWord M S (2 : M),
        (F a).HasPath v ∧ Δ.act hACA t v = w := by
      obtain ⟨t, ht, v, hv, hvw⟩ := Δ.translated_finite_cover hACA hK T V hT hinv hdense
        Q hcoverV (e a) w hw
      obtain ⟨z, hz, hzv⟩ := (Δ.atTime (e a)).exists_preimage_of_image_hasPath hACA V hv
      refine ⟨t, ht, v, (hF a v).mpr ⟨z, hz, ?_⟩, hvw⟩
      simpa only [Δ.atTime_act] using hzv
    obtain ⟨t, _, v, hv, hvw⟩ := LanguageLimit.finite_action_cover hACA F A hA hcof Δ Q w hcoverF
    exact ⟨t, v, hv, hvw⟩
  obtain ⟨q, hq, hinc⟩ := Δ.interior_of_shift_cover hACA hK (fun _ _ ↦ rfl)
    T B hT hinv hsub hcoverB
  obtain ⟨z, hz, hqz⟩ := T.exists_path_of_live hACA hq
  let d := max (mUnpair1 q) (L + 1)
  obtain ⟨c, hc, _⟩ := hz d
  have hqc : IsSeqPrefixM K q (mPair d c) := by
    rw [isSeqPrefixM_iff, mUnpair1_mPair hACA.1.1.1, mUnpair2_mPair hACA.1.1.1]
    exact ⟨le_max_left _ _, fun i hi ↦ (hqz i hi).trans
      (hc.2 i (hi.trans_le (le_max_left _ _))).symm⟩
  refine ⟨mPair d c, T.live_of_path hACA (hc.isCodedSeq hACA.1.1.1) hz
    ((nodeAgrees_pair_iff hACA.1.1.1 z).mpr hc.2), ?_, ?_⟩
  · rw [mUnpair1_mPair hACA.1.1.1]
    exact (ExpArith.lt_add_one L).trans_le (le_max_right _ _)
  · intro w hw hcw
    have hqw : NodeAgrees K q w := fun i hi ↦
      (hqc.2 i hi).trans (hcw i (hi.trans_le hqc.1))
    exact hcollapse w (hinc w hw hqw)

end BoundedHindman
