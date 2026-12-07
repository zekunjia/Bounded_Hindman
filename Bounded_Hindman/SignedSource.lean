import Bounded_Hindman.NaturalExtension
import Bounded_Hindman.RegionalRelation

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def PositiveSources {r K : M} (T : WordTree M S r K) (d : CodedWord M S r) : Prop :=
  ∀ f, T.HasPath f → ∀ L B : M, ∃ b : M, B < b ∧
    ∀ x : M, 0 < x → x ≤ L → d (b + x) = f x

def LocalSyndeticAgreement {r K : M} (T : WordTree M S r K) : Prop :=
  ∀ L : M, ∃ p : M, T.Live p ∧ ∃ D : Set M, D ∈ S ∧ ∃ R : M,
    0 < R ∧ (∀ B : M, ∃ n : M, B < n ∧ n ≤ B + R ∧ n ∈ D) ∧
    ∀ n ∈ D, ∀ u v : CodedWord M S r,
      T.HasPath u → NodeAgrees K p u → T.HasPath v → NodeAgrees K p v →
      ∀ x : M, 0 < x → x ≤ L → u (n + x) = v (n + x)

namespace SignedWords

noncomputable def centerCoordinate (s p : M) : M :=
  modelSub (s + 1 + mUnpair1 p) (mUnpair2 p)

theorem centerCoordinate_spec (hI0 : ModelsISigma 0 M S) {s p : M} (hp : p < s) :
    0 < centerCoordinate s p ∧ centerCoordinate s p ≤ (s + 1) + (s + 1) ∧
      mUnpair2 p + centerCoordinate s p = s + 1 + mUnpair1 p := by
  have hb : mUnpair2 p < s + 1 :=
    ((mUnpair2_le_self hI0 p).trans_lt hp).trans (ExpArith.lt_add_one s)
  have ha : mUnpair1 p ≤ s + 1 :=
    le_of_lt (((mUnpair1_le_self hI0 p).trans_lt hp).trans (ExpArith.lt_add_one s))
  have hbal : mUnpair2 p + centerCoordinate s p = s + 1 + mUnpair1 p :=
    add_modelSub_of_le ((le_of_lt hb).trans le_self_add)
  refine ⟨?_, (modelSub_le _ _).trans (add_le_add le_rfl ha), hbal⟩
  apply lt_of_not_ge
  intro hx
  have hx0 : centerCoordinate s p = 0 := le_antisymm hx zero_le
  have heq : mUnpair2 p = s + 1 + mUnpair1 p := by simpa only [hx0, add_zero] using hbal
  exact (ne_of_lt (hb.trans_le le_self_add)) heq

theorem center_read (hACA : ModelsACA0 M S) {r : M} {w : CodedWord M S r}
    (hw : SignedCoherent w) {s p : M} (hp : p < s) (n : M) :
    (positiveShift hACA.1.1.1).act hACA n w p =
      tail hACA 0 (s + 1) w (n + centerCoordinate s p) := by
  have hbal := (centerCoordinate_spec hACA.1.1.1 hp).2.2
  change w (mPair (mUnpair1 p + n) (mUnpair2 p)) =
    w (mPair (0 + (n + centerCoordinate s p)) (s + 1))
  rw [zero_add]
  apply hw
  calc
    (mUnpair1 p + n) + (s + 1) = n + (s + 1 + mUnpair1 p) := by ring
    _ = n + (mUnpair2 p + centerCoordinate s p) := by rw [hbal]
    _ = (n + centerCoordinate s p) + mUnpair2 p := by ring

theorem cofinal_sources_of_tails (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (d : CodedWord M S r) (hsource : PositiveSources T d)
    {z : CodedWord M S r} (hcoh : SignedCoherent z)
    (htails : ∀ a b, T.HasPath (tail hACA a b z)) :
    ((positiveShift hACA.1.1.1).orbitFamily hACA (extend hACA d)).CofinalLimit z := by
  intro s B
  obtain ⟨b, hb, hocc⟩ := hsource (tail hACA 0 (s + 1) z) (htails 0 (s + 1))
    ((s + 1) + (s + 1)) B
  refine ⟨b + (s + 1), hb.trans_le le_self_add, fun p hp ↦ ?_⟩
  have hspec := centerCoordinate_spec hACA.1.1.1 hp
  have hdiff : modelSub (b + (s + 1) + mUnpair1 p) (mUnpair2 p) =
      b + centerCoordinate s p := by
    apply modelSub_eq_of_add
    calc
      b + (s + 1) + mUnpair1 p = b + (s + 1 + mUnpair1 p) := add_assoc _ _ _
      _ = b + (mUnpair2 p + centerCoordinate s p) := by rw [hspec.2.2]
      _ = mUnpair2 p + (b + centerCoordinate s p) := by ring
  have hread := center_read hACA hcoh hp 0
  simp only [ReindexAction.act_zero, zero_add] at hread
  change (positiveShift hACA.1.1.1).act hACA (b + (s + 1)) (extend hACA d) p = z p
  calc
    (positiveShift hACA.1.1.1).act hACA (b + (s + 1)) (extend hACA d) p =
        d (modelSub (b + (s + 1) + mUnpair1 p) (mUnpair2 p)) := by
      conv_lhs => rw [← mPair_mUnpair hACA.1.1.1 p]
      rw [extend_shift_pair]
    _ = d (b + centerCoordinate s p) := by rw [hdiff]
    _ = tail hACA 0 (s + 1) z (centerCoordinate s p) :=
      hocc _ hspec.1 hspec.2.1
    _ = z p := hread.symm

theorem notThickSensitive_of_tails (hACA : ModelsACA0 M S) {r K : M}
    (T U : WordTree M S r K)
    (hU : U.UnboundedLengths)
    (hUi : U.ForwardInvariant hACA (positiveShift hACA.1.1.1))
    (hdense : T.DenseOrbits hACA ReindexAction.oneSidedShift)
    (hcoh : ∀ w, U.HasPath w → SignedCoherent w)
    (htails : ∀ w, U.HasPath w → ∀ a b, T.HasPath (tail hACA a b w))
    (hagreement : LocalSyndeticAgreement T) :
    RegionalRelation.NotThickSensitive hACA U := by
  intro s
  obtain ⟨p, hp, D, hD, R, hR, hsyn, hequal⟩ := hagreement ((s + 1) + (s + 1))
  obtain ⟨f, hf, hpf⟩ := T.exists_path_of_live hACA hp
  obtain ⟨z, hz⟩ := U.hasPath_of_unbounded hACA hU
  obtain ⟨q, hq⟩ := hdense (tail hACA 0 (s + 1) z) (htails z hz 0 (s + 1))
    f hf (mUnpair1 p)
  let w := (positiveShift hACA.1.1.1).act hACA q z
  have hw : U.HasPath w := hUi z hz q
  have htailw : tail hACA 0 (s + 1) w =
      ReindexAction.oneSidedShift.act hACA q (tail hACA 0 (s + 1) z) :=
    (tailMap hACA.1.1.1 0 (s + 1)).act_semiconjugates hACA
      (tailMap_semiconjugates hACA.1.1.1 0 (s + 1)) q z
  have hpw : NodeAgrees K p (tail hACA 0 (s + 1) w) := by
    rw [htailw]
    exact fun i hi ↦ (hpf i hi).trans (hq i hi).symm
  let N := (tailMap hACA.1.1.1 0 (s + 1)).bound (mUnpair1 p)
  obtain ⟨c, hc, _⟩ := hw N
  let v := mPair N c
  have hvvalid : IsCodedSeqM r K v := hc.isCodedSeq hACA.1.1.1
  have hvw : NodeAgrees K v w := (nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2
  have hvlive : U.Live v := U.live_of_path hACA hvvalid hw hvw
  have hp_of_node (u : CodedWord M S r) (hu : NodeAgrees K v u) :
      NodeAgrees K p (tail hACA 0 (s + 1) u) := by
    intro i hi
    have hidx := (tailMap hACA.1.1.1 0 (s + 1)).idx_lt_bound (mUnpair1 p) i hi
    have hua := (nodeAgrees_pair_iff hACA.1.1.1 u).mp hu
    exact (hpw i hi).trans ((hc.2 _ hidx).symm.trans (hua _ hidx))
  refine ⟨v, hvlive, D, hD, R, hR, hsyn, fun n hn u u' hu hpu hu' hpu' i hi ↦ ?_⟩
  have hspec := centerCoordinate_spec hACA.1.1.1 hi
  rw [center_read hACA (hcoh u hu) hi n, center_read hACA (hcoh u' hu') hi n]
  exact hequal n hn (tail hACA 0 (s + 1) u) (tail hACA 0 (s + 1) u')
    (htails u hu 0 (s + 1)) (hp_of_node u hpu)
    (htails u' hu' 0 (s + 1)) (hp_of_node u' hpu')
    _ hspec.1 hspec.2.1

end SignedWords

end BoundedHindman
