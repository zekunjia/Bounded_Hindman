import Bounded_Hindman.ImageFamilies
import Bounded_Hindman.CodedBaire

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace CodedReindexMap

theorem interior_of_image_interior (P : CodedReindexMap M S)
    (hACA : ModelsACA0 M S) {r K : M} (hr : r ≤ exp2 K)
    (T F : WordTree M S r K) (n : M)
    (hsub : ∀ w : CodedWord M S r, F.HasPath w → T.HasPath w)
    (hpres : ∀ w : CodedWord M S r, T.HasPath w → T.HasPath (P.act hACA w))
    (hunique : ∀ v w : CodedWord M S r, WordAgree v w n →
      P.act hACA v = P.act hACA w → v = w)
    (p : M) (hp : T.Live p)
    (himage : ∀ w : CodedWord M S r, T.HasPath w → NodeAgrees K p w →
      (P.imageTree hACA F).HasPath w) :
    ∃ q : M, T.Live q ∧ ∀ w : CodedWord M S r,
      T.HasPath w → NodeAgrees K q w → F.HasPath w := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  let U := T.cylinder hACA p
  let pieces := WordTreeFamily.cylinders hACA F (fun i ↦ mPair n i)
    (ArithFunction.mPair hI0 (ArithFunction.const n) (ArithFunction.var 0))
  let G := (CodedReindexFamily.const P).imageFamily hACA pieces
  have hU : U.UnboundedLengths := by
    intro d
    obtain ⟨q, hq, hd, hcomp⟩ := hp.2 d
    exact ⟨q, ⟨hq, hcomp⟩, hd⟩
  have hcover (w : CodedWord M S r) (hw : U.HasPath w) : ∃ i : M, (G i).HasPath w := by
    have hw' := (T.hasPath_cylinder_iff hACA p w).mp hw
    obtain ⟨z, hz, hzw⟩ := P.exists_preimage_of_image_hasPath hACA F (himage w hw'.1 hw'.2)
    obtain ⟨c, hc, _⟩ := hz n
    have hpiece : (pieces c).HasPath z :=
      (F.hasPath_cylinder_iff hACA (mPair n c) z).mpr
        ⟨hz, (nodeAgrees_pair_iff hI0 z).mpr hc.2⟩
    refine ⟨c, ?_⟩
    rw [← hzw]
    exact P.image_hasPath_of_map hACA hr (pieces c) hpiece
  obtain ⟨i, q, hq, hinc⟩ := U.exists_cylinder_of_closed_cover hACA G hU hcover
  obtain ⟨w₀, hw₀, hqw₀⟩ := U.exists_path_of_live hACA hq
  have hG₀ := hinc w₀ hw₀ hqw₀
  obtain ⟨z, hzpiece, hzw⟩ := P.exists_preimage_of_image_hasPath hACA (pieces i) hG₀
  have hz' := (F.hasPath_cylinder_iff hACA (mPair n i) z).mp hzpiece
  have hzT := hsub z hz'.1
  have hτz := (nodeAgrees_pair_iff hI0 z).mp hz'.2
  let m := max (mUnpair1 p) (mUnpair1 q)
  let d := max n (P.bound m)
  obtain ⟨c, hc, _⟩ := hzT d
  have hcLive : T.Live (mPair d c) := T.live_of_path hACA (hc.isCodedSeq hI0) hzT
    ((nodeAgrees_pair_iff hI0 z).mpr hc.2)
  refine ⟨mPair d c, hcLive, fun v hv hcv ↦ ?_⟩
  have hcv' := (nodeAgrees_pair_iff hI0 v).mp hcv
  have hvz : WordAgree v z d := fun k hk ↦ (hcv' k hk).symm.trans (hc.2 k hk)
  have hmaps : WordAgree (P.act hACA v) w₀ m := by
    rw [← hzw]
    exact P.act_agree hACA (hvz.mono (le_max_right _ _))
  have hw₀' := (T.hasPath_cylinder_iff hACA p w₀).mp hw₀
  have hpv : NodeAgrees K p (P.act hACA v) := fun k hk ↦
    (hw₀'.2 k hk).trans (hmaps k (hk.trans_le (le_max_left _ _))).symm
  have hqv : NodeAgrees K q (P.act hACA v) := fun k hk ↦
    (hqw₀ k hk).trans (hmaps k (hk.trans_le (le_max_right _ _))).symm
  have hUv : U.HasPath (P.act hACA v) :=
    (T.hasPath_cylinder_iff hACA p (P.act hACA v)).mpr ⟨hpres v hv, hpv⟩
  obtain ⟨y, hypiece, hyv⟩ := P.exists_preimage_of_image_hasPath hACA (pieces i)
    (hinc (P.act hACA v) hUv hqv)
  have hy' := (F.hasPath_cylinder_iff hACA (mPair n i) y).mp hypiece
  have hτy := (nodeAgrees_pair_iff hI0 y).mp hy'.2
  have hvy : WordAgree v y n := fun k hk ↦
    (hvz k (hk.trans_le (le_max_left _ _))).trans ((hτz k hk).symm.trans (hτy k hk))
  exact (hunique v y hvy hyv.symm).symm ▸ hy'.1

end CodedReindexMap

namespace ReindexAction

theorem shift_prefix_tail_unique (D : ReindexAction M S)
    (hACA : ModelsACA0 M S) (hidx : ∀ t i : M, D.idx t i = t + i)
    {r : M} (t : M) (v w : CodedWord M S r)
    (hpre : WordAgree v w t) (hmap : D.act hACA t v = D.act hACA t w) : v = w := by
  apply CodedWord.ext
  intro i
  by_cases hi : i < t
  · exact hpre i hi
  · have hti : t ≤ i := not_lt.mp hi
    have heq := congrArg (fun z : CodedWord M S r ↦ z (subM i t)) hmap
    simpa only [act_apply, hidx, add_subM_cancel hti] using heq

theorem interior_of_shift_cover (D : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r K : M} (hr : r ≤ exp2 K)
    (hidx : ∀ t i : M, D.idx t i = t + i)
    (T F : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA D)
    (hsub : ∀ w : CodedWord M S r, F.HasPath w → T.HasPath w)
    (hcover : ∀ w : CodedWord M S r, T.HasPath w →
      ∃ t : M, ∃ v : CodedWord M S r, F.HasPath v ∧ D.act hACA t v = w) :
    ∃ p : M, T.Live p ∧ ∀ w : CodedWord M S r,
      T.HasPath w → NodeAgrees K p w → F.HasPath w := by
  let G := (CodedReindexFamily.ofAction D).imageFamily hACA (WordTreeFamily.const hACA F)
  have hGcover (w : CodedWord M S r) (hw : T.HasPath w) : ∃ t : M, (G t).HasPath w := by
    obtain ⟨t, v, hv, rfl⟩ := hcover w hw
    refine ⟨t, ?_⟩
    change ((D.atTime t).imageTree hACA F).HasPath (D.act hACA t v)
    rw [← D.atTime_act]
    exact (D.atTime t).image_hasPath_of_map hACA hr F hv
  obtain ⟨t, p, hp, hinc⟩ := T.exists_cylinder_of_closed_cover hACA G hT hGcover
  apply (D.atTime t).interior_of_image_interior hACA hr T F t hsub
    (fun w hw ↦ by simpa only [D.atTime_act] using hinv w hw t)
    (fun v w hpre hmap ↦ D.shift_prefix_tail_unique hACA hidx t v w hpre
      (by simpa only [D.atTime_act] using hmap)) p hp
  exact hinc

end ReindexAction

end BoundedHindman
