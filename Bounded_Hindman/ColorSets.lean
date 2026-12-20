import Bounded_Hindman.ArithRecursion
import Bounded_Hindman.CodedProducts
import Bounded_Hindman.ReturnTest

/-!
# A minimal family of color sets

All finite searches and the construction of a homogeneous set are internal to
the given model. We stabilize which colors can occur in each column, one
coded pair (position, color) at a time.
-/

namespace BoundedHindman.ColorSets

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

private theorem stable (hACA : ModelsACA0 M S) (V : M → Prop) (R : M → M → Prop)
    (hV : ArithDefinable S (fun v : Fin 1 → M ↦ V (v 0)))
    (hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (hne : ∃ a, V a) (n : M) :
    ∃ a, V a ∧ ∀ b, V b → (∀ k, R b k → R a k) → ∀ k < n, R a k → R b k := by
  classical
  let P := fun i : M ↦ ∃ a, V a ∧
    ∀ b, V b → (∀ k, R b k → R a k) → ∀ k < i, R a k → R b k
  have hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)) := by
    have ha := hV.reindex ![(1 : Fin 2)]
    have hb := hV.reindex ![(2 : Fin 3)]
    have hra := hR.reindex ![(1 : Fin 4), 3]
    have hrb := hR.reindex ![(2 : Fin 4), 3]
    have hbnd := (ArithFunction.var (3 : Fin 4) (S := S)).lt (.var 0)
    apply (ha.and (hb.imp ((hrb.imp hra).all.imp
      (hbnd.imp (hra.imp hrb)).all)).all).ex.congr
    intro v
    simp [P, Fin.snoc]
  have h0 : P 0 := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, fun _ _ _ k hk ↦ ((not_lt_of_ge zero_le) hk).elim⟩
  have hs (i : M) (hi : P i) : P (i + 1) := by
    obtain ⟨a, ha, hmin⟩ := hi
    by_cases hex : ∃ b, V b ∧ (∀ k, R b k → R a k) ∧ ¬ R b i
    · obtain ⟨b, hb, hba, hmiss⟩ := hex
      refine ⟨b, hb, ?_⟩
      intro d hd hdb k hk hbk
      rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hk) with hlt | rfl
      · exact hmin d hd (fun j hj ↦ hba j (hdb j hj)) k hlt (hba k hbk)
      · exact (hmiss hbk).elim
    · refine ⟨a, ha, ?_⟩
      intro d hd hda k hk hak
      rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hk) with hlt | rfl
      · exact hmin d hd hda k hlt hak
      · exact Classical.byContradiction fun h ↦ hex ⟨d, hd, hda, h⟩
  exact hP.induction hACA h0 hs n

/-- A finite block reads color q at position i. -/
private def Reads (w i q : M) : Prop :=
  i < mUnpair1 w ∧ seqAt 2 (mUnpair2 w) i = q

private theorem reads_arith (hI0 : ModelsISigma 0 M S) {n : ℕ}
    {w i q : (Fin n → M) → M} (hw : ArithFunction S w)
    (hi : ArithFunction S i) (hq : ArithFunction S q) :
    ArithDefinable S (fun v ↦ Reads (w v) (i v) (q v)) :=
  (hi.lt (.mUnpair1 hI0 hw)).and
    ((ArithFunction.seqAt hI0 (.const 2) (.mUnpair2 hI0 hw) hi).eq hq)

/-- The source contains u at p. -/
private def Copy (c : CodedWord M S 3) (u p : M) : Prop :=
  ∀ i < mUnpair1 u, seqAt 2 (mUnpair2 u) i = c (p+i)

private theorem copy_arith (hACA : ModelsACA0 M S) (c : CodedWord M S 3)
    {n : ℕ} {u p : (Fin n → M) → M} (hu : ArithFunction S u)
    (hp : ArithFunction S p) :
    ArithDefinable S (fun v ↦ Copy c (u v) (p v)) :=
  (ReindexAction.oneSidedShift.orbitFamily hACA c).nodeAgrees_arith hACA.1.1.1
    (K := 2) hu hp

/-- Exactly the finite search for a witness to membership in S_x. -/
private def Witness (c : CodedWord M S 3) (T : WordTree M S 3 2)
    (u A C x q p w : M) : Prop :=
  C < p ∧ Copy c u p ∧ T.Live w ∧ IsSeqPrefixM 2 u w ∧ Reads w (p+A+x) q

private theorem witness_arith (hACA : ModelsACA0 M S) (c : CodedWord M S 3)
    (T : WordTree M S 3 2) {n : ℕ}
    {u A C x q p w : (Fin n → M) → M}
    (hu : ArithFunction S u) (hA : ArithFunction S A) (hC : ArithFunction S C)
    (hx : ArithFunction S x) (hq : ArithFunction S q) (hp : ArithFunction S p)
    (hw : ArithFunction S w) :
    ArithDefinable S (fun v ↦ Witness c T (u v) (A v) (C v) (x v) (q v) (p v) (w v)) :=
  (hC.lt hp).and ((copy_arith hACA c hu hp).and ((T.live_definable hACA.1.1.1 hw).and
    ((ArithDefinable.seqPrefix hACA.1.1.1 (.const 2) hu hw).and
      (reads_arith hACA.1.1.1 hw ((hp.add hA).add hx) hq))))

private def Reach (c : CodedWord M S 3) (T : WordTree M S 3 2)
    (u A C x q : M) : Prop :=
  ∃ p w : M, Witness c T u A C x q p w

private theorem reach_iff (hACA : ModelsACA0 M S) (c : CodedWord M S 3)
    (T : WordTree M S 3 2) (u A C x q : M) :
    Reach c T u A C x q ↔
      ∃ (F : CodedWord M S 3) (p : M), T.HasPath F ∧ NodeAgrees 2 u F ∧
        C < p ∧ Copy c u p ∧ F (p+A+x) = q := by
  have hI : ModelsISigma 0 M S := hACA.1.1.1
  constructor
  · rintro ⟨p, w, hp, hcopy, hw, hpre, hlt, heq⟩
    obtain ⟨F, hF, hwF⟩ := T.exists_path_of_live hACA hw
    exact ⟨F, p, hF, (fun i hi ↦ (hpre.2 i hi).trans (hwF i (hi.trans_le hpre.1))),
      hp, hcopy, (hwF _ hlt).symm.trans heq⟩
  · rintro ⟨F, p, hF, huF, hp, hcopy, heq⟩
    let n := max (mUnpair1 u) (p+A+x+1)
    obtain ⟨d, hd, _⟩ := hF n
    have hlt : p+A+x < n := (ExpArith.lt_add_one _).trans_le (le_max_right _ _)
    refine ⟨p, mPair n d, hp, hcopy, T.live_of_path hACA (hd.isCodedSeq hI) hF
      ((nodeAgrees_pair_iff hI F).mpr hd.2), ?_, ?_⟩
    · rw [isSeqPrefixM_iff, mUnpair1_mPair hI, mUnpair2_mPair hI]
      exact ⟨le_max_left _ _, fun i hi ↦
        (huF i hi).trans (hd.2 i (hi.trans_le (le_max_left _ _))).symm⟩
    · rw [Reads, mUnpair1_mPair hI, mUnpair2_mPair hI]
      exact ⟨hlt, (hd.2 _ hlt).trans heq⟩

private theorem stable_reach (hACA : ModelsACA0 M S) (c : CodedWord M S 3)
    (T : WordTree M S 3 2) (hT : T.UnboundedLengths) (r : M) :
    ∃ u A C : M, T.Live u ∧ 0 < mUnpair1 u ∧
      ∀ w A' C' : M, T.Live w → 0 < mUnpair1 w →
        (∀ x q, Reach c T w A' C' x q → Reach c T u A C x q) →
        ∀ x < r, ∀ q < 3, Reach c T u A C x q → Reach c T w A' C' x q := by
  have hI : ModelsISigma 0 M S := hACA.1.1.1
  let V := fun a : M ↦ T.Live (mUnpair1 a) ∧ 0 < mUnpair1 (mUnpair1 a)
  let R := fun a k : M ↦ Reach c T (mUnpair1 a) (mUnpair1 (mUnpair2 a))
    (mUnpair2 (mUnpair2 a)) (mUnpair1 k) (mUnpair2 k)
  have hV : ArithDefinable S (fun v : Fin 1 → M ↦ V (v 0)) := by
    have hu := ArithFunction.mUnpair1 hI (ArithFunction.var (0 : Fin 1))
    exact (T.live_definable hI hu).and ((ArithFunction.const 0).lt (.mUnpair1 hI hu))
  have hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)) := by
    have ha := ArithFunction.var (0 : Fin 4) (S := S)
    have hk := ArithFunction.var (1 : Fin 4) (S := S)
    have ht := witness_arith hACA c T (.mUnpair1 hI ha)
      (.mUnpair1 hI (.mUnpair2 hI ha)) (.mUnpair2 hI (.mUnpair2 hI ha))
      (.mUnpair1 hI hk) (.mUnpair2 hI hk) (.var 2) (.var 3)
    exact ht.ex.ex.congr (fun v ↦ by simp [R, Reach, Fin.snoc])
  have hne : ∃ a, V a := by
    obtain ⟨F, hF⟩ := T.hasPath_of_unbounded hACA hT
    obtain ⟨b, hb, _⟩ := hF 1
    refine ⟨mPair (mPair 1 b) 0, ?_⟩
    simp only [V, mUnpair1_mPair hI]
    exact ⟨T.live_of_path hACA (hb.isCodedSeq hI) hF
      ((nodeAgrees_pair_iff hI F).mpr hb.2), zero_lt_one⟩
  let n := rowBound r 3
  obtain ⟨a, ha, hmin⟩ := stable hACA V R hV hR hne n
  refine ⟨mUnpair1 a, mUnpair1 (mUnpair2 a), mUnpair2 (mUnpair2 a), ha.1, ha.2, ?_⟩
  intro w A' C' hw hw0 hsub x hx q hq h
  have hbound : mPair x q < n := mPair_lt_rowBound_of_le hI hx.le hq.le
  let b := mPair w (mPair A' C')
  have hb : V b := by simpa only [V, b, mUnpair1_mPair hI] using And.intro hw hw0
  have hba (k : M) : R b k → R a k := by
    simp only [R, b, mUnpair1_mPair hI, mUnpair2_mPair hI]
    exact hsub _ _
  have hres := hmin b hb hba (mPair x q) hbound
  simp only [R, b, mUnpair1_mPair hI, mUnpair2_mPair hI] at hres
  exact hres h

private theorem solution_of_extensions (hACA : ModelsACA0 M S) (c : CodedWord M S 3)
    (T : WordTree M S 3 2) (v t q : M) (hv : T.Live v) (hvq : Reads v t q)
    (hstep : ∀ w : M, T.Live w → IsSeqPrefixM 2 v w → ∀ C : M, Reach c T w 0 C (2*t) q) :
    ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e := by
  have hI : ModelsISigma 0 M S := hACA.1.1.1
  -- The state is a pair consisting of a cutoff and an allowed extension of v.
  let R := fun a b : M ↦ T.Live (mUnpair2 a) → IsSeqPrefixM 2 v (mUnpair2 a) →
    Witness c T (mUnpair2 a) 0 (mUnpair1 a) (2*t) q (mUnpair1 b) (mUnpair2 b)
  have hR : ArithDefinable S (fun z : Fin 2 → M ↦ R (z 0) (z 1)) := by
    have hw := ArithFunction.mUnpair2 hI (ArithFunction.var (0 : Fin 2))
    exact (T.live_definable hI hw).imp
      ((ArithDefinable.seqPrefix hI (.const 2) (.const v) hw).imp
        (witness_arith hACA c T hw (.const 0) (.mUnpair1 hI (.var 0))
          (.const (2*t)) (.const q) (.mUnpair1 hI (.var 1)) (.mUnpair2 hI (.var 1))))
  have htot (a : M) : ∃ b : M, R a b := by
    by_cases h : T.Live (mUnpair2 a) ∧ IsSeqPrefixM 2 v (mUnpair2 a)
    · obtain ⟨p, w, hw⟩ := hstep _ h.1 h.2 (mUnpair1 a)
      refine ⟨mPair p w, fun _ _ ↦ ?_⟩
      simpa only [mUnpair1_mPair hI, mUnpair2_mPair hI] using hw
    · exact ⟨0, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  obtain ⟨g, hg, hgs⟩ := hR.exists_coded_choice hACA htot
  have hgf := ArithFunction.of_isCodedFun hI hg
  have hga : ArithFunction S (fun z : Fin 2 → M ↦ g (z 1)) := hgf.reindex ![1]
  obtain ⟨a, ha, ha0, has⟩ := exists_arith_recursion hACA (fun _ b ↦ g b) hga (mPair 0 v)
  let w := fun i : M ↦ mUnpair2 (a i)
  let p := fun i : M ↦ mUnpair1 (a i)
  have haf := ArithFunction.of_isCodedFun hI ha
  have hwf : ArithFunction S (fun z : Fin 1 → M ↦ w (z 0)) := .mUnpair2 hI haf
  have hpf : ArithFunction S (fun z : Fin 1 → M ↦ p (z 0)) := .mUnpair1 hI haf
  have hnext (i : M) (hi : T.Live (w i)) (hip : IsSeqPrefixM 2 v (w i)) :
      Witness c T (w i) 0 (p i) (2*t) q (p (i+1)) (w (i+1)) := by
    simp only [w, p, has]
    exact hgs (a i) hi hip
  let Inv := fun i : M ↦ T.Live (w i) ∧ IsSeqPrefixM 2 v (w i) ∧ i ≤ p i ∧
    ∀ j ≤ i, IsSeqPrefixM 2 (w j) (w i)
  have hInv : ArithDefinable S (fun z : Fin 1 → M ↦ Inv (z 0)) := by
    have hpre := ArithDefinable.seqPrefix hI (.const 2)
      (hwf.reindex ![(1 : Fin 2)]) (hwf.reindex ![(0 : Fin 2)])
    have hle := (ArithFunction.var (1 : Fin 2) (S := S)).le (.var 0)
    have hall := (hle.imp hpre).all
    exact ((T.live_definable hI hwf).and
      ((ArithDefinable.seqPrefix hI (.const 2) (.const v) hwf).and
        (((ArithFunction.var 0).le hpf).and hall))).congr
      (fun z ↦ by simp [Inv, Fin.snoc])
  have hi0 : Inv 0 := by
    have h0 : w 0 = v := by rw [show w 0 = mUnpair2 (a 0) from rfl, ha0, mUnpair2_mPair hI]
    refine ⟨h0.symm ▸ hv, h0.symm ▸ seqPrefix_refl _ _, zero_le, ?_⟩
    intro j hj
    rw [le_antisymm hj zero_le]
    exact seqPrefix_refl _ _
  have his (i : M) (hi : Inv i) : Inv (i+1) := by
    obtain ⟨hp, _, hlive, hpre, _⟩ := hnext i hi.1 hi.2.1
    refine ⟨hlive, seqPrefix_trans hi.2.1 hpre,
      ExpArith.add_one_le_iff.mpr (hi.2.2.1.trans_lt hp), ?_⟩
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact seqPrefix_trans (hi.2.2.2 j (ExpArith.lt_add_one_iff.mp hlt)) hpre
    · exact seqPrefix_refl _ _
  have hvalid (i : M) : Inv i := hInv.induction hACA hi0 his i
  have hsucc (i : M) := hnext i (hvalid i).1 (hvalid i).2.1
  let H := {x : M | ∃ i : M, p (i+1) + t = x}
  have hH : H ∈ S := by
    have hind := (ArithFunction.var (1 : Fin 2) (S := S)).add (.const 1)
    have hp := hpf.comp (fun _ ↦ fun z : Fin 2 → M ↦ z 1+1) (fun _ ↦ hind)
    have hh : ArithDefinable S (fun z : Fin 1 → M ↦ ∃ i : M, p (i+1) + t = z 0) :=
      ((hp.add (.const t)).eq (.var 0)).ex.congr (fun z ↦ by simp [Fin.snoc])
    exact hh.comprehension hACA
  have hgt (i : M) : i < p (i+1) + t :=
    (ExpArith.lt_add_one i).trans_le ((hvalid (i+1)).2.2.1.trans le_self_add)
  have hpair (i j : M) (hij : i < j) :
      c ((p (i+1)+t)+(p (j+1)+t)) = q := by
    have hmark : Reads (w (i+1)) (p (i+1)+2*t) q := by
      simpa only [add_zero] using (hsucc i).2.2.2.2
    have hpre := (hvalid j).2.2.2 (i+1) (ExpArith.add_one_le_iff.mpr hij)
    have hcopy := (hsucc j).2.1 _ (hmark.1.trans_le hpre.1)
    calc
      c ((p (i+1)+t)+(p (j+1)+t)) = c (p (j+1)+(p (i+1)+2*t)) := congrArg c.val (by ring)
      _ = q := hcopy.symm.trans ((hpre.2 _ hmark.1).symm.trans hmark.2)
  refine ⟨H, hH, fun i ↦ ⟨_, ⟨i, rfl⟩, hgt i⟩, q, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact zero_le.trans_lt (hgt i)
  · rintro _ ⟨i, rfl⟩
    have hpre := (hvalid i).2.1
    have hcopy := (hsucc i).2.1 _ (hvq.1.trans_le hpre.1)
    exact hcopy.symm.trans ((hpre.2 _ hvq.1).symm.trans hvq.2)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hlt
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair i j hij
    · exact (lt_irrefl _ hlt).elim
    · rw [add_comm]
      exact hpair j i hji

/-- If `c` has no solution, choose a block `u`, an offset `A`, a threshold `C`,
and color sets `D x` for `x < r`. If `u` occurs at `p > C` in `c`, every path
`F` in `T` beginning with `u` satisfies `F (p + A + x) ∈ D x`. In contrast,
if `u` occurs at `i` and `j` in a path `Z` in `T` and `i + j + A + x = 2 * t`,
then `Z t ∉ D x`. -/
theorem minimal (hACA : ModelsACA0 M S) (c : CodedWord M S 3)
    (T : WordTree M S 3 2) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA ReindexAction.oneSidedShift)
    (hNo : ¬ ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e) (r : M) :
    ∃ u A C : M, ∃ D : M → Set M, T.Live u ∧ 0 < mUnpair1 u ∧
      (∀ (F : CodedWord M S 3) (p : M), T.HasPath F → NodeAgrees 2 u F →
        C < p → NodeAgrees 2 u (ReindexAction.oneSidedShift.act hACA p c) →
        ∀ x < r, F (p+A+x) ∈ D x) ∧
      (∀ (Z : CodedWord M S 3) (i j : M), T.HasPath Z →
        NodeAgrees 2 u (ReindexAction.oneSidedShift.act hACA i Z) →
        NodeAgrees 2 u (ReindexAction.oneSidedShift.act hACA j Z) →
        ∀ x < r, ∀ t : M, i+j+A+x=2*t → Z t ∉ D x) := by
  have hI : ModelsISigma 0 M S := hACA.1.1.1
  obtain ⟨u, A, C, hu, hu0, hmin⟩ := stable_reach hACA c T hT r
  refine ⟨u, A, C, (fun x ↦ {q | Reach c T u A C x q}), hu, hu0, ?_, ?_⟩
  · intro F p hF huF hp hcopy x _
    exact (reach_iff hACA c T u A C x _).mpr ⟨F, p, hF, huF, hp, hcopy, rfl⟩
  intro Z i j hZ hi hj x hx t heq hq
  let L := max (max (i + mUnpair1 u) (j + mUnpair1 u)) (t+1)
  obtain ⟨d, hd, _⟩ := hZ L
  let v := mPair L d
  have hv : T.Live v := T.live_of_path hACA (hd.isCodedSeq hI) hZ
    ((nodeAgrees_pair_iff hI Z).mpr hd.2)
  have hvZ : NodeAgrees 2 v Z := (nodeAgrees_pair_iff hI Z).mpr hd.2
  have ht : t < mUnpair1 v := by
    rw [show v = mPair L d from rfl, mUnpair1_mPair hI]
    exact (ExpArith.lt_add_one t).trans_le (le_max_right _ _)
  have hbi (k : M) (hk : k < mUnpair1 u) : i+k < mUnpair1 v := by
    rw [show v = mPair L d from rfl, mUnpair1_mPair hI]
    exact (add_lt_add_right hk i).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hbj (k : M) (hk : k < mUnpair1 u) : j+k < mUnpair1 v := by
    rw [show v = mPair L d from rfl, mUnpair1_mPair hI]
    exact (add_lt_add_right hk j).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  apply hNo
  apply solution_of_extensions hACA c T v t (Z t) hv ⟨ht, hvZ t ht⟩
  intro w hw hvw B
  let C' := max C B
  let A' := i+j+A
  have hsub (y q : M) (h : Reach c T w A' C' y q) : Reach c T u A C y q := by
    obtain ⟨F, p, hF, hwF, hp, hcopy, hval⟩ := (reach_iff hACA c T _ _ _ _ _).mp h
    apply (reach_iff hACA c T _ _ _ _ _).mpr
    refine ⟨ReindexAction.oneSidedShift.act hACA i F, p+j, hinv F hF i, ?_,
      ((le_max_left C B).trans_lt hp).trans_le le_self_add, ?_, ?_⟩
    · intro k hk
      have hlen := hbi k hk
      exact (hi k hk).trans ((hvZ _ hlen).symm.trans
        ((hvw.2 _ hlen).trans (hwF _ (hlen.trans_le hvw.1))))
    · intro k hk
      have hlen := hbj k hk
      rw [add_assoc p j k]
      exact (hj k hk).trans ((hvZ _ hlen).symm.trans
        ((hvw.2 _ hlen).trans (hcopy _ (hlen.trans_le hvw.1))))
    · change F (i + (p+j+A+y)) = q
      rw [show i + (p+j+A+y) = p+A'+y by dsimp [A']; ac_rfl]
      exact hval
  have hreach := hmin w A' C' hw ((zero_le.trans_lt ht).trans_le hvw.1)
    hsub x hx (Z t) (Z.bound t) hq
  obtain ⟨p, z, hp, hcopy, hz, hwz, hread⟩ := hreach
  refine ⟨p, z, (le_max_right C B).trans_lt hp, hcopy, hz, hwz, ?_⟩
  rw [add_zero, ← heq, ← add_assoc]
  exact hread

end BoundedHindman.ColorSets

namespace BoundedHindman

open ExpArith ColorSets

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

/-- The single-return case of the preceding extraction, using the tree
of prefixes of Q (not assumed shift invariant). -/
theorem ReturnClass.marked (h : ModelsACA0 M S) (c Q : CodedWord M S 3)
    (hmark : ∀ l B : M, ∃ n : M, B < n ∧
      WordAgree (ReindexAction.oneSidedShift.act h n c) Q l ∧ Q n = Q 0) :
    ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e := by
  have hI : ModelsISigma 0 M S := h.1.1.1
  let T : WordTree M S 3 2 := {
    nodes := {p | IsCodedSeqM 3 2 p ∧ Copy Q p 0}
    coded := ((ArithDefinable.codedSeq hI (.const 3) (.const 2)
      (.var (0 : Fin 1))).and (copy_arith h Q (.var 0) (.const 0))).comprehension h
    valid := fun _ hp ↦ hp.1
    prefix_closed := fun _ _ hp hq hpre ↦ ⟨hp, fun i hi ↦
      (hpre.2 i hi).trans (hq.2 i (hi.trans_le hpre.1))⟩
  }
  have hQ : T.HasPath Q := by
    intro n
    obtain ⟨d, hd⟩ := exists_wordPrefix h.1 three_width Q n
    refine ⟨d, hd, hd.isCodedSeq hI, ?_⟩
    simp only [Copy, mUnpair1_mPair hI, mUnpair2_mPair hI, zero_add]
    exact hd.2
  obtain ⟨d, hd, _⟩ := hQ 1
  have hv := T.live_of_path h (hd.isCodedSeq hI) hQ ((nodeAgrees_pair_iff hI Q).mpr hd.2)
  apply solution_of_extensions h c T (mPair 1 d) 0 (Q 0) hv
  · rw [Reads, mUnpair1_mPair hI, mUnpair2_mPair hI]
    exact ⟨zero_lt_one, hd.2 _ zero_lt_one⟩
  intro w hw _ B
  have hwQ : NodeAgrees 2 w Q := by
    have hcopy : Copy Q w 0 := (T.mem_of_live h hw).2
    simpa only [Copy, NodeAgrees, zero_add] using hcopy
  obtain ⟨n, hn, hmatch, hq⟩ := hmark (mUnpair1 w) B
  refine (reach_iff h c T _ _ _ _ _).mpr ⟨Q, n, hQ, hwQ, hn, ?_, ?_⟩
  · exact fun i hi ↦ (hwQ i hi).trans (hmatch i hi).symm
  · simpa using hq

end BoundedHindman
