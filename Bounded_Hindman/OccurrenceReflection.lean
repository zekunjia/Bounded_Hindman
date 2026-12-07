import Bounded_Hindman.AffineExtraction

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def HasOrdinarySolution (S : Set (Set M)) (c : M → Bool) : Prop :=
  ∃ H ∈ S, Unbounded H ∧ ∃ e : Bool, Homogeneous c H e

def EvenPrefixSource (c f : M → Bool) (b N : M) : Prop :=
  ∀ x : M, 0 < x → x ≤ N → c (2 * (b + x)) = f x

def ReflectionAt (c f : M → Bool) (n N B : M) : Prop :=
  ∀ b : M, B < b → EvenPrefixSource c f b N →
    f (b + n) = !(c (2 * b + n))

def ReflectionThrough (c f : M → Bool) (L N B : M) : Prop :=
  ∀ b : M, B < b → EvenPrefixSource c f b N →
    ∀ x : M, 0 < x → x ≤ L → f (b + x) = !(c (2 * b + x))

namespace Occurrence

def BadStep (c f : M → Bool) (n p b : M) : Prop :=
  p < b ∧ EvenPrefixSource c f b (n + p) ∧
    f (b + n) = c (2 * b + n)

def badStepFormula {m : ℕ} (tn tp tb : L2Term m) : L2Formula m 2 :=
  .and (.lt tp tb)
    (.and
      (.bdAllLe (.add tn tp)
        (.imp (.lt .zero (.var (Fin.last m)))
          ((L2Formula.mem 0 (.mul (.natLit 2) (.add tb.lift (.var (Fin.last m))))).iff
            (.mem 1 (.var (Fin.last m))))))
      ((L2Formula.mem 1 (.add tb tn)).iff
        (.mem 0 (.add (.mul (.natLit 2) tb) tn))))

theorem isSigma0_badStepFormula {m : ℕ} (tn tp tb : L2Term m) :
    (badStepFormula tn tp tb).IsSigma0 :=
  .and (.lt _ _)
    (.and (.bdAllLe _ (.imp (.lt _ _) ((L2Formula.IsSigma0.mem _ _).iff (.mem _ _))))
      ((L2Formula.IsSigma0.mem _ _).iff (.mem _ _)))

theorem holds_badStepFormula_iff {m : ℕ} (c f : M → Bool)
    (tn tp tb : L2Term m) (v : Fin m → M) :
    (badStepFormula tn tp tb).Holds v ![bitSet c, bitSet f] ↔
      BadStep c f (tn.eval v) (tp.eval v) (tb.eval v) := by
  simp only [badStepFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdAllLe, L2Formula.holds_imp, L2Formula.holds_iff,
    L2Formula.holds_mem, L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul,
    L2Term.eval_natLit, L2Term.eval_lift, L2Term.eval_zero, Fin.snoc_last,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
    bitSet, Set.mem_ofPred_eq, Affine.bool_eq_iff_true, BadStep, EvenPrefixSource]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun x ↦ by tauto

theorem exists_next (hRCA : ModelsRCA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (n : M) (hbad : ∀ p : M, ∃ b : M, BadStep c f n p b) (p : M) :
    ∃ b : M, BadStep c f n p b ∧ ∀ d < b, ¬ BadStep c f n p d := by
  let φ : L2Formula 3 2 := badStepFormula (.var 0) (.var 1) (.var 2)
  have hφ : φ.IsSigma0 := isSigma0_badStepFormula _ _ _
  have hP : ∀ j : Fin 2, (![bitSet c, bitSet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hc
    · exact hf
  have hev (b : M) : φ.Holds (Fin.snoc ![n, p] b) ![bitSet c, bitSet f] ↔
      BadStep c f n p b := holds_badStepFormula_iff c f _ _ _ _
  obtain ⟨b, hb⟩ := hbad p
  obtain ⟨d, hd, hmin⟩ := exists_least_sigma0 hRCA.1.1 φ hφ ![n, p]
    ![bitSet c, bitSet f] hP ⟨b, (hev b).mpr hb⟩
  exact ⟨d, (hev d).mp hd, fun b hbd hb ↦ hmin b hbd ((hev b).mpr hb)⟩

noncomputable def next (hRCA : ModelsRCA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (n : M) (hbad : ∀ p : M, ∃ b : M, BadStep c f n p b) (p : M) : M :=
  Classical.choose (exists_next hRCA c f hc hf n hbad p)

theorem next_spec (hRCA : ModelsRCA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (n : M) (hbad : ∀ p : M, ∃ b : M, BadStep c f n p b) (p : M) :
    BadStep c f n p (next hRCA c f hc hf n hbad p) ∧
      ∀ d < next hRCA c f hc hf n hbad p, ¬ BadStep c f n p d :=
  Classical.choose_spec (exists_next hRCA c f hc hf n hbad p)

def nextGraphFormula : L2Formula 3 2 :=
  .and (badStepFormula (.var 0) (.var 1) (.var 2))
    (.bdAllLt (.var 2) ((badStepFormula (.var 0) (.var 1) (.var 3)).not))

theorem isSigma0_nextGraphFormula : nextGraphFormula.IsSigma0 :=
  .and (isSigma0_badStepFormula _ _ _)
    (.bdAllLt _ (isSigma0_badStepFormula _ _ _).not)

theorem isCodedFun_next (hRCA : ModelsRCA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (n : M) (hbad : ∀ p : M, ∃ b : M, BadStep c f n p b) :
    IsCodedFun M S (next hRCA c f hc hf n hbad) := by
  have hP : ∀ j : Fin 2, (![bitSet c, bitSet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hc
    · exact hf
  apply hRCA.1.isCodedFun_of_isSigma0 nextGraphFormula isSigma0_nextGraphFormula
    ![n] ![bitSet c, bitSet f] hP (next hRCA c f hc hf n hbad)
  intro p b
  simp only [nextGraphFormula, L2Formula.holds_and, L2Formula.holds_bdAllLt,
    L2Formula.holds_not, holds_badStepFormula_iff, L2Term.eval_var]
  change (BadStep c f n p b ∧ ∀ d < b, ¬ BadStep c f n p d) ↔ _
  have hn := next_spec hRCA c f hc hf n hbad p
  constructor
  · rintro ⟨hb, hmin⟩
    apply le_antisymm
    · by_contra h
      exact hn.2 b (not_le.mp h) hb
    · by_contra h
      exact hmin _ (not_le.mp h) hn.1
  · intro h
    simpa only [h] using hn

def doubleAffineRange (u : M → M) (n : M) : Set M :=
  {t | ∃ i : M, t = 2 * u (i + 1) + n}

theorem le_twice_add (b n : M) : b ≤ 2 * b + n := by
  calc
    b ≤ b + b := le_self_add
    _ = 2 * b := (two_mul b).symm
    _ ≤ 2 * b + n := le_self_add

theorem doubleAffineRange_mem (hRCA : ModelsRCA0 M S)
    (u : M → M) (hu : IsCodedFun M S u) (hge : ∀ i, i ≤ u i) (n : M) :
    doubleAffineRange u n ∈ S := by
  let φ : L2Formula 2 1 := .bdExLe (.var 1) (.bdExLe (.var 1)
    (.and (mPairMemFormula 0 (.add (.var 2) .one) (.var 3))
      (.eq (.var 1) (.add (.mul (.natLit 2) (.var 3)) (.var 0)))))
  have hφ : φ.IsSigma0 := .bdExLe _ (.bdExLe _
    (.and (isSigma0_mPairMemFormula _ _ _) (.eq _ _)))
  have hev (t : M) : φ.Holds (Fin.snoc ![n] t) ![codedGraph u] ↔
      t ∈ doubleAffineRange u n := by
    simp only [φ, L2Formula.holds_bdExLe, L2Formula.holds_and,
      L2Formula.holds_eq, holds_mPairMemFormula_iff hRCA.1.1,
      L2Term.eval_var, L2Term.eval_add, L2Term.eval_one,
      L2Term.eval_mul, L2Term.eval_natLit, Nat.cast_ofNat]
    change (∃ i ≤ t, ∃ b ≤ t, mPair (i + 1) b ∈ codedGraph u ∧ t = 2 * b + n) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1]
    constructor
    · rintro ⟨i, _, b, _, hib, ht⟩
      exact ⟨i, by rwa [← hib] at ht⟩
    · rintro ⟨i, rfl⟩
      have hbt := le_twice_add (u (i + 1)) n
      exact ⟨i, (le_of_lt (ExpArith.lt_add_one i)).trans ((hge (i + 1)).trans hbt),
        u (i + 1), hbt, rfl, rfl⟩
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 φ hφ ![n] ![codedGraph u]
    (fun j ↦ by fin_cases j; exact hu)
  convert hc using 1
  ext t
  exact (hev t).symm

theorem solution_of_bad_steps (hRCA : ModelsRCA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (n : M) (hn : 0 < n)
    (hbad : ∀ p : M, ∃ b : M, BadStep c f n p b) :
    HasOrdinarySolution S c := by
  let g := next hRCA c f hc hf n hbad
  have hg : IsCodedFun M S g := isCodedFun_next hRCA c f hc hf n hbad
  have hgt (p : M) : p < g p := (next_spec hRCA c f hc hf n hbad p).1.1
  let u := Affine.iterate hRCA g hg
  have hu : IsCodedFun M S u := Affine.isCodedFun_iterate hRCA g hg
  have hge (i : M) : i ≤ u i := Affine.iterate_ge_id hRCA g hg hgt i
  have hmono : StrictMono u := Affine.iterate_strictMono hRCA g hg hgt
  have hstep (i : M) : BadStep c f n (u i) (u (i + 1)) := by
    change BadStep c f n (u i) (Affine.iterate hRCA g hg (i + 1))
    rw [Affine.iterate_succ]
    exact (next_spec hRCA c f hc hf n hbad (u i)).1
  let H := doubleAffineRange u n
  have hHS : H ∈ S := doubleAffineRange_mem hRCA u hu hge n
  have hHU : Unbounded H := by
    intro B
    refine ⟨2 * u (B + 1) + n, ⟨B, rfl⟩, ?_⟩
    exact lt_of_lt_of_le (ExpArith.lt_add_one B)
      ((hge (B + 1)).trans (le_twice_add (u (B + 1)) n))
  obtain ⟨e, he⟩ := exists_unbounded_phase_image H id c hHU
  let He : Set M := {x | x ∈ H ∧ c x = e}
  have hHe : He ∈ S := phase_part_mem hRCA H hHS c hc e
  refine ⟨He, hHe, ?_, e, ?_, ?_, ?_⟩
  · intro B
    obtain ⟨x, hx, hxc, hBx⟩ := he B
    exact ⟨x, ⟨hx, hxc⟩, hBx⟩
  · rintro x ⟨⟨i, rfl⟩, _⟩
    exact lt_of_lt_of_le hn le_add_self
  · exact fun x hx ↦ hx.2
  · rintro x ⟨⟨i, rfl⟩, hic⟩ y ⟨⟨j, rfl⟩, _⟩ hxy
    have hij : i < j := by
      by_contra h
      have hji : j ≤ i := not_lt.mp h
      have hle : 2 * u (j + 1) + n ≤ 2 * u (i + 1) + n :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (hmono.monotone (add_le_add hji (le_refl 1))) zero_le)
          (le_refl n)
      exact (not_lt_of_ge hle) hxy
    have hprior : u (i + 1) ≤ u j :=
      hmono.monotone (ExpArith.add_one_le_iff.mpr hij)
    have hpos : 0 < u (i + 1) + n := lt_of_lt_of_le hn le_add_self
    have hbound : u (i + 1) + n ≤ n + u j := by
      simpa only [add_comm n] using add_le_add hprior (le_refl n)
    calc
      c ((2 * u (i + 1) + n) + (2 * u (j + 1) + n)) =
          c (2 * (u (j + 1) + (u (i + 1) + n))) := congrArg c (by ring)
      _ = f (u (i + 1) + n) := (hstep j).2.1 _ hpos hbound
      _ = c (2 * u (i + 1) + n) := (hstep i).2.2
      _ = e := hic

theorem bool_eq_of_ne_not (a b : Bool) (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

end Occurrence

theorem occurrence_reflection_one (hRCA : ModelsRCA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (hNo : ¬ HasOrdinarySolution S c) (n : M) (hn : 0 < n) :
    ∃ N : M, n ≤ N ∧ ∃ B : M, ReflectionAt c f n N B := by
  classical
  by_contra h
  have hbad : ∀ p : M, ∃ b : M, Occurrence.BadStep c f n p b := by
    intro p
    have hfail : ¬ ReflectionAt c f n (n + p) p :=
      fun hr ↦ h ⟨n + p, le_self_add, p, hr⟩
    simp only [ReflectionAt] at hfail
    push Not at hfail
    obtain ⟨b, hpb, hsource, hmark⟩ := hfail
    exact ⟨b, hpb, hsource, Occurrence.bool_eq_of_ne_not _ _ hmark⟩
  exact hNo (Occurrence.solution_of_bad_steps hRCA c f hc hf n hn hbad)

namespace Occurrence

def evenPrefixFormula {m : ℕ} (tb tN : L2Term m) : L2Formula m 2 :=
  .bdAllLe tN
    (.imp (.lt .zero (.var (Fin.last m)))
      ((L2Formula.mem 0 (.mul (.natLit 2) (.add tb.lift (.var (Fin.last m))))).iff
        (.mem 1 (.var (Fin.last m)))))

theorem holds_evenPrefixFormula_iff {m : ℕ} (c f : M → Bool)
    (tb tN : L2Term m) (v : Fin m → M) :
    (evenPrefixFormula tb tN).Holds v ![bitSet c, bitSet f] ↔
      EvenPrefixSource c f (tb.eval v) (tN.eval v) := by
  simp only [evenPrefixFormula, L2Formula.holds_bdAllLe, L2Formula.holds_imp,
    L2Formula.holds_lt, L2Formula.holds_iff, L2Formula.holds_mem,
    L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_natLit,
    L2Term.eval_lift, L2Term.eval_zero, Fin.snoc_last, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_ofNat, bitSet, Set.mem_ofPred_eq,
    Affine.bool_eq_iff_true, EvenPrefixSource]
  exact forall_congr' fun x ↦ by tauto

theorem bool_eq_not_iff_true (a b : Bool) :
    (a = true ↔ ¬ b = true) ↔ a = !b := by
  cases a <;> cases b <;> simp

def reflectionThroughFormula {m : ℕ} (tL tN tB : L2Term m) : L2Formula m 2 :=
  (L2Formula.imp (.lt tB.lift (.var (Fin.last m)))
    (.imp (evenPrefixFormula (.var (Fin.last m)) tN.lift)
      (.bdAllLe tL.lift
        (.imp (.lt .zero (.var (Fin.last (m + 1))))
          ((L2Formula.mem 1 (.add (.var (Fin.last m).castSucc)
            (.var (Fin.last (m + 1))))).iff
            ((L2Formula.mem 0 (.add (.mul (.natLit 2) (.var (Fin.last m).castSucc))
              (.var (Fin.last (m + 1))))).not)))))).all

theorem holds_reflectionThroughFormula_iff {m : ℕ} (c f : M → Bool)
    (tL tN tB : L2Term m) (v : Fin m → M) :
    (reflectionThroughFormula tL tN tB).Holds v ![bitSet c, bitSet f] ↔
      ReflectionThrough c f (tL.eval v) (tN.eval v) (tB.eval v) := by
  simp only [reflectionThroughFormula, L2Formula.holds_all, L2Formula.holds_imp,
    L2Formula.holds_lt, L2Formula.holds_bdAllLe,
    L2Formula.holds_iff, L2Formula.holds_not, L2Formula.holds_mem,
    L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_natLit,
    L2Term.eval_lift, L2Term.eval_zero, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
    bitSet, Set.mem_ofPred_eq, bool_eq_not_iff_true, ReflectionThrough]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ imp_congr ?_ ?_
  · simpa only [L2Term.eval_var, L2Term.eval_lift, Fin.snoc_last, bitSet] using
      holds_evenPrefixFormula_iff c f (.var (Fin.last m)) tN.lift (Fin.snoc v b)
  · exact forall_congr' fun x ↦ by tauto

def reflectionBoundFormula : L2Formula 1 2 :=
  (L2Formula.and (.le (.var 0) (.var 1))
    (reflectionThroughFormula (.var 0) (.var 1) (.var 2))).ex.ex

theorem holds_reflectionBoundFormula_iff (c f : M → Bool) (v : Fin 1 → M) :
    reflectionBoundFormula.Holds v ![bitSet c, bitSet f] ↔
      ∃ N : M, v 0 ≤ N ∧ ∃ B : M, ReflectionThrough c f (v 0) N B := by
  simp only [reflectionBoundFormula, L2Formula.holds_ex, L2Formula.holds_and,
    L2Formula.holds_le, holds_reflectionThroughFormula_iff, L2Term.eval_var]
  exact exists_congr fun N ↦ by tauto

end Occurrence

theorem occurrence_reflection (hACA : ModelsACA0 M S)
    (c f : M → Bool) (hc : bitSet c ∈ S) (hf : bitSet f ∈ S)
    (hNo : ¬ HasOrdinarySolution S c) (L : M) :
    ∃ N : M, L ≤ N ∧ ∃ B : M, ReflectionThrough c f L N B := by
  let A : Set M := {r | ∃ N : M, r ≤ N ∧ ∃ B : M, ReflectionThrough c f r N B}
  have hP : ∀ j : Fin 2, (![bitSet c, bitSet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hc
    · exact hf
  have hAS : A ∈ S := by
    have hcomp := hACA.2 Occurrence.reflectionBoundFormula Fin.elim0
      ![bitSet c, bitSet f] hP
    convert hcomp using 1
    ext r
    exact (Occurrence.holds_reflectionBoundFormula_iff c f (Fin.snoc Fin.elim0 r)).symm
  have hbase : (0 : M) ∈ A := by
    refine ⟨0, le_rfl, 0, fun b _ _ x hx hx0 ↦ ?_⟩
    exact False.elim ((not_lt_of_ge hx0) hx)
  have hstep : ∀ r : M, r ∈ A → r + 1 ∈ A := by
    intro r hr
    obtain ⟨N, hrN, B, hbound⟩ := hr
    have hrpos : 0 < r + 1 := lt_of_le_of_lt zero_le (ExpArith.lt_add_one r)
    obtain ⟨N', hrN', B', hnew⟩ := occurrence_reflection_one hACA.1 c f hc hf hNo
      (r + 1) hrpos
    refine ⟨max N N', hrN'.trans (le_max_right _ _), max B B', ?_⟩
    intro b hb hsource x hx hxr
    have hsource_old : EvenPrefixSource c f b N :=
      fun y hy hyN ↦ hsource y hy (hyN.trans (le_max_left _ _))
    have hsource_new : EvenPrefixSource c f b N' :=
      fun y hy hyN ↦ hsource y hy (hyN.trans (le_max_right _ _))
    rcases lt_or_eq_of_le hxr with hlt | heq
    · exact hbound b (lt_of_le_of_lt (le_max_left _ _) hb) hsource_old x hx
        (ExpArith.lt_add_one_iff.mp hlt)
    · simpa only [heq] using hnew b
        (lt_of_le_of_lt (le_max_right _ _) hb) hsource_new
  let φ : L2Formula 1 1 := .mem 0 (.var 0)
  have hev (r : M) : φ.Holds (Fin.snoc Fin.elim0 r) ![A] ↔ r ∈ A := by
    rfl
  exact (hev L).mp (hACA.1.1.1 φ (.mem _ _) Fin.elim0 ![A]
    (fun j ↦ by fin_cases j; exact hAS) ((hev 0).mpr hbase)
    (fun r hr ↦ (hev (r + 1)).mpr (hstep r ((hev r).mp hr))) L)

end BoundedHindman
