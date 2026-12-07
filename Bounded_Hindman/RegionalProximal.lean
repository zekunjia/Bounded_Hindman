import Bounded_Hindman.RegionalRelation

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace RegionalRelation

theorem windowBound_mono {n m s N P t : M} (hn : n ≤ N) (hm : m ≤ P) (hs : s ≤ t) :
    windowBound n m s ≤ windowBound N P t := by
  have ha := add_le_add hs hn
  have hb := add_le_add hs hm
  have hab := add_le_add ha hb
  exact add_le_add (add_le_add (mul_le_mul hab (add_le_add hab le_rfl) zero_le zero_le) hb) le_rfl

theorem positive_eq_shift (hACA : ModelsACA0 M S) {r : M} (n : M)
    (w : CodedWord M S r) :
    (SignedWords.positiveShift hACA.1.1.1).act hACA n w = SignedWords.shift hACA n 0 w := by
  simp only [SignedWords.shift, ReindexAction.act_zero]

theorem shift_eq_of_balance (hACA : ModelsACA0 M S) {r : M}
    {w : CodedWord M S r} (hw : SignedCoherent w) {n m a b : M}
    (h : n + b = a + m) : SignedWords.shift hACA n m w = SignedWords.shift hACA a b w := by
  apply CodedWord.ext
  intro p
  conv_lhs => rw [← mPair_mUnpair hACA.1.1.1 p]
  conv_rhs => rw [← mPair_mUnpair hACA.1.1.1 p]
  simp only [SignedWords.shift_apply_pair]
  apply hw
  calc
    (mUnpair1 p + n) + (mUnpair2 p + b) = (mUnpair1 p + mUnpair2 p) + (n + b) := by ring
    _ = (mUnpair1 p + mUnpair2 p) + (a + m) := by rw [h]
    _ = (mUnpair1 p + a) + (mUnpair2 p + m) := by ring

theorem undo_shift_with_forward (hACA : ModelsACA0 M S) {r : M}
    {w : CodedWord M S r} (hw : SignedCoherent w) (a b i : M) :
    SignedWords.shift hACA (b + i) a (SignedWords.shift hACA a b w) =
      (SignedWords.positiveShift hACA.1.1.1).act hACA i w := by
  rw [← SignedWords.shift_add, positive_eq_shift]
  apply shift_eq_of_balance hACA hw
  ring

theorem positive_commute (hACA : ModelsACA0 M S) {r : M} (a b : M)
    (w : CodedWord M S r) :
    (SignedWords.positiveShift hACA.1.1.1).act hACA a
      ((SignedWords.positiveShift hACA.1.1.1).act hACA b w) =
    (SignedWords.positiveShift hACA.1.1.1).act hACA b
      ((SignedWords.positiveShift hACA.1.1.1).act hACA a w) := by
  rw [← ReindexAction.act_add, add_comm a b, ReindexAction.act_add]

theorem exists_common_backward_cylinder (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ a b : M,
      T.HasPath (SignedWords.shift hACA a b w))
    (hReturns : T.UniformCylinderReturns hACA (SignedWords.positiveShift hACA.1.1.1))
    {p : M} (hp : T.Live p) :
    ∃ D : M, 0 < D ∧ ∀ x y : CodedWord M S r, T.HasPath x → T.HasPath y →
      WordAgree x y (windowBound D D (mUnpair1 p)) →
      ∃ k : M, k ≤ D ∧ NodeAgrees K p (SignedWords.shift hACA k D x) ∧
        NodeAgrees K p (SignedWords.shift hACA k D y) := by
  obtain ⟨z, hz, hpz⟩ := T.exists_path_of_live hACA hp
  obtain ⟨D, hD, hret⟩ := hReturns p hp.1 ⟨z, hz, hpz⟩
  refine ⟨D, hD, fun x y hx _ hxy ↦ ?_⟩
  obtain ⟨k, _, hk, hkp⟩ := hret (SignedWords.shift hACA 0 D x) (hInv x hx 0 D) 0
  have hkD : k ≤ D := by simpa only [zero_add] using hk
  have hpx : NodeAgrees K p (SignedWords.shift hACA k D x) := by
    simpa only [positive_eq_shift, ← SignedWords.shift_add, add_zero, zero_add] using hkp
  have hclose := shift_agree hACA k D (hxy.mono (windowBound_mono hkD le_rfl le_rfl))
  exact ⟨k, hkD, hpx, fun i hi ↦ (hpx i hi).trans (hclose i hi)⟩

theorem no_signed_separation_interval (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ a b : M,
      T.HasPath (SignedWords.shift hACA a b w))
    (hCoherent : ∀ w : CodedWord M S r, T.HasPath w → SignedCoherent w)
    (hReturns : T.UniformCylinderReturns hACA (SignedWords.positiveShift hACA.1.1.1))
    {p s R : M} {D : Set M}
    (hD : ∀ B : M, ∃ n : M, B < n ∧ n ≤ B + R ∧ n ∈ D)
    (hGood : ∀ n ∈ D, ∀ u v : CodedWord M S r,
      T.HasPath u → NodeAgrees K p u → T.HasPath v → NodeAgrees K p v →
      WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA n u)
        ((SignedWords.positiveShift hACA.1.1.1).act hACA n v) s)
    {u v : CodedWord M S r} (hu : T.HasPath u) (hv : T.HasPath v)
    (hpu : NodeAgrees K p u) (hpv : NodeAgrees K p v) (a b : M)
    (hsep : ∀ i ≤ R, ¬ WordAgree (SignedWords.shift hACA (a + i) b u)
      (SignedWords.shift hACA (a + i) b v) s) : False := by
  let L : M := mUnpair1 p + windowBound (a + R) b s
  have hlen : mUnpair1 p ≤ L := le_self_add
  have hwindow (i : M) (hi : i ≤ R) : windowBound (a + i) b s ≤ L :=
    (windowBound_mono (add_le_add le_rfl hi) le_rfl le_rfl).trans le_add_self
  have hdense := hReturns.denseOrbits hACA hr T (SignedWords.positiveShift hACA.1.1.1)
  obtain ⟨k, hk⟩ := hdense u hu v hv L
  let v' := (SignedWords.positiveShift hACA.1.1.1).act hACA k u
  have hv' : T.HasPath v' := by
    change T.HasPath ((SignedWords.positiveShift hACA.1.1.1).act hACA k u)
    rw [positive_eq_shift]
    exact hInv u hu k 0
  have hpv' : NodeAgrees K p v' := fun i hi ↦ (hpv i hi).trans (hk i (hi.trans_le hlen)).symm
  have hsep' (i : M) (hi : i ≤ R) :
      ¬ WordAgree (SignedWords.shift hACA (a + i) b u) (SignedWords.shift hACA (a + i) b v') s := by
    intro heq
    exact hsep i hi (heq.trans (shift_agree hACA (a + i) b (hk.mono (hwindow i hi))))
  let L' := L + windowBound k 0 L
  obtain ⟨c, hc, _⟩ := hu L'
  have hcu : NodeAgrees K (mPair L' c) u := (nodeAgrees_pair_iff hACA.1.1.1 u).mpr hc.2
  obtain ⟨_, _, hreturn⟩ := hReturns (mPair L' c) (hc.isCodedSeq hACA.1.1.1) ⟨u, hu, hcu⟩
  obtain ⟨t, hbt, _, hct⟩ := hreturn u hu b
  have htu : WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA t u) u L' := by
    have hct' := (nodeAgrees_pair_iff hACA.1.1.1 _).mp hct
    exact fun i hi ↦ (hct' i hi).symm.trans (hc.2 i hi)
  have htv : WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA t v') v' L := by
    have hh := shift_agree hACA k 0 (htu.mono (show windowBound k 0 L ≤ L' from le_add_self))
    simpa only [← positive_eq_shift, ← positive_commute hACA t k] using hh
  have hsepReturn (i : M) (hi : i ≤ R) : ¬ WordAgree
      (SignedWords.shift hACA (a + i) b ((SignedWords.positiveShift hACA.1.1.1).act hACA t u))
      (SignedWords.shift hACA (a + i) b ((SignedWords.positiveShift hACA.1.1.1).act hACA t v')) s := by
    intro heq
    have h0 := shift_agree hACA (a + i) b
      (htu.mono ((hwindow i hi).trans (show L ≤ L' from le_self_add)))
    have h1 := shift_agree hACA (a + i) b (htv.mono (hwindow i hi))
    exact hsep' i hi (h0.symm.trans (heq.trans h1))
  let j := modelSub t b
  have ht : b + j = t := add_modelSub_of_le hbt.le
  obtain ⟨n, hstart, hn, hnD⟩ := hD (a + j)
  let i := modelSub n (a + j)
  have hi_eq : (a + j) + i = n := add_modelSub_of_le hstart.le
  have hiR : i ≤ R := by
    apply (add_le_add_iff_left (a + j)).mp
    rw [hi_eq]
    exact hn
  have heq (w : CodedWord M S r) (hw : T.HasPath w) :
      SignedWords.shift hACA (a + i) b ((SignedWords.positiveShift hACA.1.1.1).act hACA t w) =
        (SignedWords.positiveShift hACA.1.1.1).act hACA n w := by
    rw [positive_eq_shift, positive_eq_shift, ← SignedWords.shift_add]
    apply shift_eq_of_balance hACA (hCoherent w hw)
    calc
      ((a + i) + t) + 0 = ((a + j) + i) + (b + 0) := by rw [← ht]; ring
      _ = n + (b + 0) := by rw [hi_eq]
  have hbad := hsepReturn i hiR
  rw [heq u hu, heq v' hv'] at hbad
  exact hbad (hGood n hnD u v' hu hpu hv' hpv')

theorem Related.positiveProximal (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ a b : M,
      T.HasPath (SignedWords.shift hACA a b w))
    (hCoherent : ∀ w : CodedWord M S r, T.HasPath w → SignedCoherent w)
    (hReturns : T.UniformCylinderReturns hACA (SignedWords.positiveShift hACA.1.1.1))
    (hNotThick : NotThickSensitive hACA T)
    {x y : CodedWord M S r} (hQ : Related hACA T x y) : PositiveProximal hACA x y := by
  classical
  by_contra hnot
  obtain ⟨s, b₀, hsep⟩ := exists_separated_shift hACA hnot
  let x' := (SignedWords.positiveShift hACA.1.1.1).act hACA b₀ x
  let y' := (SignedWords.positiveShift hACA.1.1.1).act hACA b₀ y
  have hQ' : Related hACA T x' y' := by
    change Related hACA T ((SignedWords.positiveShift hACA.1.1.1).act hACA b₀ x)
      ((SignedWords.positiveShift hACA.1.1.1).act hACA b₀ y)
    rw [positive_eq_shift, positive_eq_shift]
    exact hQ.shift hACA hInv b₀ 0
  obtain ⟨p, hp, D, _, R, _, hD, hGood⟩ := hNotThick s
  obtain ⟨N, _, hback⟩ := exists_common_backward_cylinder hACA T hInv hReturns hp
  let precision := windowBound N N (mUnpair1 p) + windowBound R 0 s
  obtain ⟨u, v, hu, hv, n, m, hux, hvy, hmeet⟩ := hQ' precision
  have hsepuv (i : M) (hi : i ≤ R) : ¬ WordAgree
      ((SignedWords.positiveShift hACA.1.1.1).act hACA i u)
      ((SignedWords.positiveShift hACA.1.1.1).act hACA i v) s := by
    intro heq
    have hb : windowBound i 0 s ≤ precision :=
      (windowBound_mono hi le_rfl le_rfl).trans le_add_self
    have hx := shift_agree hACA i 0 (hux.mono hb)
    have hy := shift_agree hACA i 0 (hvy.mono hb)
    have huv : WordAgree (SignedWords.shift hACA i 0 u) (SignedWords.shift hACA i 0 v) s := by
      simpa only [← positive_eq_shift] using heq
    have hxy := hx.symm.trans (huv.trans hy)
    apply hsep i
    simpa only [← positive_eq_shift] using hxy
  obtain ⟨k, _, hpu, hpv⟩ := hback (SignedWords.shift hACA n m u) (SignedWords.shift hACA n m v)
    (hInv u hu n m) (hInv v hv n m) (hmeet.mono le_self_add)
  let u₀ := SignedWords.shift hACA k N (SignedWords.shift hACA n m u)
  let v₀ := SignedWords.shift hACA k N (SignedWords.shift hACA n m v)
  have hu₀ : T.HasPath u₀ := hInv _ (hInv u hu n m) k N
  have hv₀ : T.HasPath v₀ := hInv _ (hInv v hv n m) k N
  apply no_signed_separation_interval hACA hr T hInv hCoherent hReturns hD hGood
    hu₀ hv₀ hpu hpv (N + m) (k + n)
  intro i hi heq
  apply hsepuv i hi
  have hcancel (w : CodedWord M S r) (hw : T.HasPath w) :
      SignedWords.shift hACA ((N + m) + i) (k + n)
        (SignedWords.shift hACA k N (SignedWords.shift hACA n m w)) =
      (SignedWords.positiveShift hACA.1.1.1).act hACA i w := by
    rw [← SignedWords.shift_add hACA k N n m w]
    exact undo_shift_with_forward hACA (hCoherent w hw) (k + n) (N + m) i
  simpa only [u₀, v₀, hcancel u hu, hcancel v hv] using heq

end RegionalRelation

end BoundedHindman
