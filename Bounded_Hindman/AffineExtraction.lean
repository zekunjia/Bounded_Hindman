import Bounded_Hindman.ModelPrinciples
import Bounded_Hindman.TernaryPower

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def MarkedReturns (d f : M → Bool) (a : M) : Prop :=
  ∀ L : M, 0 < L → ∀ B : M, ∃ b : M, B < b ∧
    (∀ x : M, 0 < x → x ≤ L → d (b + x) = f x) ∧
    f (b + 2 * a) = f a

namespace Affine

def UnaryTrace (g : M → M) (K c n : M) : Prop :=
  seqAt K c 0 = 0 ∧ ∀ i < n, seqAt K c (i + 1) = g (seqAt K c i)

theorem exists_unaryTrace (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (n : M) :
    ∃ K c : M, UnaryTrace g K c n := by
  let step : L2Formula 3 1 := mPairMemFormula 0 (.var 1) (.var 2)
  have hstep : step.IsSigma0 := isSigma0_mPairMemFormula _ _ _
  have hev (i x y : M) :
      step.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i) x) y)
        ![codedGraph g] ↔ g x = y := by
    rw [holds_mPairMemFormula_iff hRCA.1.1]
    exact pair_mem_codedGraph_iff hRCA.1.1 g x y
  obtain ⟨K, c, _, h0, hs⟩ := ModelsISigma.exists_primRec_trace
    hRCA.1.1 hRCA.2 step hstep Fin.elim0 ![codedGraph g]
    (fun j ↦ by fin_cases j; exact hg) 0 n
    (fun i _ x ↦ ⟨g x, (hev i x (g x)).mpr rfl⟩)
  exact ⟨K, c, h0, fun i hi ↦ ((hev _ _ _).mp (hs i hi)).symm⟩

theorem unaryTrace_unique (hI0 : ModelsISigma 0 M S) (g : M → M)
    {K c L d n : M} (hc : UnaryTrace g K c n) (hd : UnaryTrace g L d n) :
    ∀ i ≤ n, seqAt K c i = seqAt L d i := by
  let v : Fin 5 → M := ![K, c, L, d, n]
  let par (j : Fin 5) : L2Term 6 := .var j.castSucc
  let idx : L2Term 6 := .var (Fin.last 5)
  let φ : L2Formula 6 0 :=
    .imp (.le idx (par 4)) (seqSameAtFormula (par 0) (par 1) (par 2) (par 3) idx)
  have hφ : φ.IsSigma0 :=
    .imp (.le _ _) (isSigma0_seqSameAtFormula _ _ _ _ _)
  have hev (i : M) : φ.Holds (Fin.snoc v i) Fin.elim0 ↔
      (i ≤ n → seqAt K c i = seqAt L d i) := by
    simp [φ, par, idx, v, holds_seqSameAtFormula_iff hI0]
  have h0 : φ.Holds (Fin.snoc v 0) Fin.elim0 :=
    (hev 0).mpr (fun _ ↦ hc.1.trans hd.1.symm)
  have hsucc : ∀ i : M, φ.Holds (Fin.snoc v i) Fin.elim0 →
      φ.Holds (Fin.snoc v (i + 1)) Fin.elim0 := by
    intro i hi
    apply (hev (i + 1)).mpr
    intro hin
    have hlt : i < n := add_one_le_iff.mp hin
    rw [hc.2 i hlt, hd.2 i hlt, (hev i).mp hi (le_of_lt hlt)]
  intro i hi
  exact (hev i).mp (hI0 φ (.of_isSigma0 hφ) v Fin.elim0
    (fun j ↦ Fin.elim0 j) h0 hsucc i) hi

theorem UnaryTrace.restrict {g : M → M} {K c n i : M}
    (hc : UnaryTrace g K c n) (hi : i ≤ n) : UnaryTrace g K c i :=
  ⟨hc.1, fun j hj ↦ hc.2 j (lt_of_lt_of_le hj hi)⟩

noncomputable def iterate (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (n : M) : M :=
  seqAt (Classical.choose (exists_unaryTrace hRCA g hg n))
    (Classical.choose (Classical.choose_spec (exists_unaryTrace hRCA g hg n))) n

theorem iterate_eq_trace (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) {K c n : M}
    (hc : UnaryTrace g K c n) : iterate hRCA g hg n = seqAt K c n := by
  exact unaryTrace_unique hRCA.1.1 g
    (Classical.choose_spec (Classical.choose_spec (exists_unaryTrace hRCA g hg n)))
    hc n le_rfl

@[simp] theorem iterate_zero (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) : iterate hRCA g hg 0 = 0 := by
  obtain ⟨K, c, hc⟩ := exists_unaryTrace hRCA g hg 0
  exact (iterate_eq_trace hRCA g hg hc).trans hc.1

theorem iterate_succ (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (n : M) :
    iterate hRCA g hg (n + 1) = g (iterate hRCA g hg n) := by
  obtain ⟨K, c, hc⟩ := exists_unaryTrace hRCA g hg (n + 1)
  rw [iterate_eq_trace hRCA g hg hc,
    iterate_eq_trace hRCA g hg (hc.restrict (le_of_lt (ExpArith.lt_add_one n)))]
  exact hc.2 n (ExpArith.lt_add_one n)

def unaryTraceFormula {m : ℕ} (tK tc tn : L2Term m) : L2Formula m 1 :=
  .and (seqAtEqFormula tK tc .zero .zero)
    (.bdAllLt tn
      (.bdExLt (.exp2 tK.lift)
        (.bdExLt (.exp2 tK.lift.lift)
          (.and
            (seqAtEqFormula tK.lift.lift.lift tc.lift.lift.lift
              (.var (Fin.last m).castSucc.castSucc) (.var (Fin.last (m + 1)).castSucc))
            (.and
              (seqAtEqFormula tK.lift.lift.lift tc.lift.lift.lift
                (.add (.var (Fin.last m).castSucc.castSucc) .one)
                (.var (Fin.last (m + 2))))
              (mPairMemFormula 0 (.var (Fin.last (m + 1)).castSucc)
                (.var (Fin.last (m + 2)))))))))

theorem isSigma0_unaryTraceFormula {m : ℕ} (tK tc tn : L2Term m) :
    (unaryTraceFormula tK tc tn).IsSigma0 :=
  .and (isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (.bdExLt _ (.bdExLt _
      (.and (isSigma0_seqAtEqFormula _ _ _ _)
        (.and (isSigma0_seqAtEqFormula _ _ _ _)
          (isSigma0_mPairMemFormula _ _ _))))))

theorem holds_unaryTraceFormula_iff (hI0 : ModelsISigma 0 M S)
    (g : M → M) {m : ℕ} (tK tc tn : L2Term m) (v : Fin m → M) :
    (unaryTraceFormula tK tc tn).Holds v ![codedGraph g] ↔
      UnaryTrace g (tK.eval v) (tc.eval v) (tn.eval v) := by
  simp only [unaryTraceFormula, L2Formula.holds_and, L2Formula.holds_bdAllLt,
    L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0,
    holds_mPairMemFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_lift,
    L2Term.eval_var, L2Term.eval_zero, L2Term.eval_one, L2Term.eval_add,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
    pair_mem_codedGraph_iff hI0]
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨h0, fun i hi ↦ ?_⟩
    obtain ⟨x, _, y, _, hx, hy, hxy⟩ := hs i hi
    exact hy.trans (hxy.symm.trans (congrArg g hx.symm))
  · rintro ⟨h0, hs⟩
    exact ⟨h0, fun i hi ↦ ⟨_, seqAt_lt hI0 _ _ _, _, seqAt_lt hI0 _ _ _,
      rfl, rfl, (hs i hi).symm⟩⟩

def iterateGraphFormula : L2Formula 2 1 :=
  (L2Formula.and
    (unaryTraceFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc))
    (seqAtEqFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc) (.var (1 : Fin 2).castSucc.castSucc))).ex.ex

def iterateNeGraphFormula : L2Formula 2 1 :=
  (L2Formula.and
    (unaryTraceFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc))
    (.not (seqAtEqFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc) (.var (1 : Fin 2).castSucc.castSucc)))).ex.ex

theorem isSigma1_iterateGraphFormula : iterateGraphFormula.IsSigma 1 :=
  .ex (.ex_isSigma0 (.and (isSigma0_unaryTraceFormula _ _ _)
    (isSigma0_seqAtEqFormula _ _ _ _)))

theorem isSigma1_iterateNeGraphFormula : iterateNeGraphFormula.IsSigma 1 :=
  .ex (.ex_isSigma0 (.and (isSigma0_unaryTraceFormula _ _ _)
    (isSigma0_seqAtEqFormula _ _ _ _).not))

theorem holds_iterateGraphFormula_iff (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (v : Fin 2 → M) :
    iterateGraphFormula.Holds v ![codedGraph g] ↔ iterate hRCA g hg (v 0) = v 1 := by
  simp only [iterateGraphFormula, L2Formula.holds_ex, L2Formula.holds_and,
    holds_unaryTraceFormula_iff hRCA.1.1, holds_seqAtEqFormula_iff hRCA.1.1,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨K, c, hc, hval⟩
    exact (iterate_eq_trace hRCA g hg hc).trans hval
  · intro h
    obtain ⟨K, c, hc⟩ := exists_unaryTrace hRCA g hg (v 0)
    exact ⟨K, c, hc, (iterate_eq_trace hRCA g hg hc).symm.trans h⟩

theorem holds_iterateNeGraphFormula_iff (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (v : Fin 2 → M) :
    iterateNeGraphFormula.Holds v ![codedGraph g] ↔ iterate hRCA g hg (v 0) ≠ v 1 := by
  simp only [iterateNeGraphFormula, L2Formula.holds_ex, L2Formula.holds_and,
    L2Formula.holds_not, holds_unaryTraceFormula_iff hRCA.1.1,
    holds_seqAtEqFormula_iff hRCA.1.1, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨K, c, hc, hval⟩ h
    exact hval ((iterate_eq_trace hRCA g hg hc).symm.trans h)
  · intro h
    obtain ⟨K, c, hc⟩ := exists_unaryTrace hRCA g hg (v 0)
    exact ⟨K, c, hc, fun hval ↦ h ((iterate_eq_trace hRCA g hg hc).trans hval)⟩

theorem isCodedFun_iterate (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) : IsCodedFun M S (iterate hRCA g hg) := by
  obtain ⟨ψ, hψ, hψeval⟩ :=
    L2Formula.exists_isPi_iff_not_of_isSigma isSigma1_iterateNeGraphFormula
  refine hRCA.1.isCodedFun_of_delta1 iterateGraphFormula ψ isSigma1_iterateGraphFormula hψ
    Fin.elim0 ![codedGraph g] (fun j ↦ by fin_cases j; exact hg)
    (iterate hRCA g hg) ?_ ?_
  · intro x y
    simpa [Fin.snoc] using holds_iterateGraphFormula_iff hRCA g hg
      (Fin.snoc (Fin.snoc Fin.elim0 x) y)
  · intro x y
    rw [hψeval M _ ![codedGraph g], holds_iterateGraphFormula_iff hRCA g hg,
      holds_iterateNeGraphFormula_iff hRCA g hg]
    exact not_not.symm

theorem iterate_distance (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (hgt : ∀ x, x < g x) (a n : M) :
    iterate hRCA g hg a + n ≤ iterate hRCA g hg (a + n) := by
  let u := iterate hRCA g hg
  let G := codedGraph u
  have hG : G ∈ S := isCodedFun_iterate hRCA g hg
  let φ : L2Formula 3 1 :=
    (L2Formula.imp (mPairMemFormula 0 (.add (.var 0) (.var 2)) (.var 3))
      (.le (.add (.var 1) (.var 2)) (.var 3))).all
  have hφ : φ.IsPi 1 := .all_isSigma0
    (.imp (isSigma0_mPairMemFormula _ _ _) (.le _ _))
  let v : Fin 2 → M := ![a, u a]
  have hev (i : M) : φ.Holds (Fin.snoc v i) ![G] ↔ u a + i ≤ u (a + i) := by
    simp only [φ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_le,
      holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var, L2Term.eval_add,
      Matrix.cons_val_zero,
      G, pair_mem_codedGraph_iff hRCA.1.1, v]
    exact ⟨fun h ↦ h _ rfl, fun h y hy ↦ hy ▸ h⟩
  have hbase : φ.Holds (Fin.snoc v 0) ![G] := (hev 0).mpr (by simp)
  have hstep : ∀ i : M, φ.Holds (Fin.snoc v i) ![G] →
      φ.Holds (Fin.snoc v (i + 1)) ![G] := by
    intro i hi
    apply (hev (i + 1)).mpr
    have hrec : u (a + (i + 1)) = g (u (a + i)) := by
      rw [← add_assoc]
      exact iterate_succ hRCA g hg (a + i)
    rw [hrec, ← add_assoc]
    exact (add_le_add ((hev i).mp hi) (le_refl 1)).trans
      (ExpArith.add_one_le_iff.mpr (hgt (u (a + i))))
  have hIP : ModelsIPi 1 M S :=
    (modelsISigma_one_iff_modelsIPi_one hRCA.1.1).mp hRCA.2
  exact (hev n).mp (hIP φ hφ v ![G]
    (fun j ↦ by fin_cases j; exact hG) hbase hstep n)

theorem iterate_ge_id (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (hgt : ∀ x, x < g x) (n : M) :
    n ≤ iterate hRCA g hg n := by
  simpa only [iterate_zero, zero_add] using iterate_distance hRCA g hg hgt 0 n

theorem iterate_strictMono (hRCA : ModelsRCA0 M S)
    (g : M → M) (hg : IsCodedFun M S g) (hgt : ∀ x, x < g x) :
    StrictMono (iterate hRCA g hg) := by
  intro a b hab
  obtain ⟨t, ht⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hab)
  rw [ht]
  have hs : iterate hRCA g hg a < iterate hRCA g hg (a + 1) := by
    rw [iterate_succ]
    exact hgt _
  exact lt_of_lt_of_le hs
    (le_self_add.trans (iterate_distance hRCA g hg hgt (a + 1) t))

def ReturnStep (d f : M → Bool) (a p b : M) : Prop :=
  p < b ∧ (∀ x ≤ 2 * a + p, 0 < x → d (b + x) = f x) ∧
    f (b + 2 * a) = f a

def returnStepFormula {m : ℕ} (ta tp tb : L2Term m) : L2Formula m 2 :=
  .and (.lt tp tb)
    (.and
      (.bdAllLe (.add (.mul (.natLit 2) ta) tp)
        (.imp (.lt .zero (.var (Fin.last m)))
          ((L2Formula.mem 0 (.add tb.lift (.var (Fin.last m)))).iff
            (.mem 1 (.var (Fin.last m))))))
      ((L2Formula.mem 1 (.add tb (.mul (.natLit 2) ta))).iff (.mem 1 ta)))

theorem isSigma0_returnStepFormula {m : ℕ} (ta tp tb : L2Term m) :
    (returnStepFormula ta tp tb).IsSigma0 :=
  .and (.lt _ _)
    (.and (.bdAllLe _ (.imp (.lt _ _) ((L2Formula.IsSigma0.mem _ _).iff (.mem _ _))))
      ((L2Formula.IsSigma0.mem _ _).iff (.mem _ _)))

theorem bool_eq_iff_true (u v : Bool) : (u = true ↔ v = true) ↔ u = v := by
  cases u <;> cases v <;> simp

theorem holds_returnStepFormula_iff {m : ℕ} (d f : M → Bool)
    (ta tp tb : L2Term m) (v : Fin m → M) :
    (returnStepFormula ta tp tb).Holds v ![bitSet d, bitSet f] ↔
      ReturnStep d f (ta.eval v) (tp.eval v) (tb.eval v) := by
  simp only [returnStepFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdAllLe, L2Formula.holds_imp, L2Formula.holds_iff,
    L2Formula.holds_mem, L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul,
    L2Term.eval_natLit, L2Term.eval_lift, L2Term.eval_zero,
    Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
    bitSet, Set.mem_ofPred_eq, bool_eq_iff_true, ReturnStep]

theorem exists_next (hRCA : ModelsRCA0 M S)
    (d f : M → Bool) (hd : bitSet d ∈ S) (hf : bitSet f ∈ S)
    (a : M) (ha : 0 < a) (hret : MarkedReturns d f a) (p : M) :
    ∃ b : M, ReturnStep d f a p b ∧ ∀ c < b, ¬ ReturnStep d f a p c := by
  let φ : L2Formula 3 2 := returnStepFormula (.var 0) (.var 1) (.var 2)
  have hφ : φ.IsSigma0 := isSigma0_returnStepFormula _ _ _
  have hP : ∀ j : Fin 2, (![bitSet d, bitSet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hd
    · exact hf
  have hev (b : M) : φ.Holds (Fin.snoc ![a, p] b) ![bitSet d, bitSet f] ↔
      ReturnStep d f a p b := holds_returnStepFormula_iff d f _ _ _ _
  have hL : 0 < 2 * a + p :=
    lt_of_lt_of_le (mul_pos ExpArith.two_pos ha) le_self_add
  obtain ⟨b, hpb, hsource, hmark⟩ := hret (2 * a + p) hL p
  obtain ⟨c, hc, hmin⟩ := exists_least_sigma0 hRCA.1.1 φ hφ ![a, p]
    ![bitSet d, bitSet f] hP
    ⟨b, (hev b).mpr ⟨hpb, fun x hx hx0 ↦ hsource x hx0 hx, hmark⟩⟩
  exact ⟨c, (hev c).mp hc, fun b hb h ↦ hmin b hb ((hev b).mpr h)⟩

noncomputable def next (hRCA : ModelsRCA0 M S)
    (d f : M → Bool) (hd : bitSet d ∈ S) (hf : bitSet f ∈ S)
    (a : M) (ha : 0 < a) (hret : MarkedReturns d f a) (p : M) : M :=
  Classical.choose (exists_next hRCA d f hd hf a ha hret p)

theorem next_spec (hRCA : ModelsRCA0 M S)
    (d f : M → Bool) (hd : bitSet d ∈ S) (hf : bitSet f ∈ S)
    (a : M) (ha : 0 < a) (hret : MarkedReturns d f a) (p : M) :
    ReturnStep d f a p (next hRCA d f hd hf a ha hret p) ∧
      ∀ c < next hRCA d f hd hf a ha hret p, ¬ ReturnStep d f a p c :=
  Classical.choose_spec (exists_next hRCA d f hd hf a ha hret p)

def nextGraphFormula : L2Formula 3 2 :=
  .and (returnStepFormula (.var 0) (.var 1) (.var 2))
    (.bdAllLt (.var 2) ((returnStepFormula (.var 0) (.var 1) (.var 3)).not))

theorem isSigma0_nextGraphFormula : nextGraphFormula.IsSigma0 :=
  .and (isSigma0_returnStepFormula _ _ _)
    (.bdAllLt _ (isSigma0_returnStepFormula _ _ _).not)

theorem isCodedFun_next (hRCA : ModelsRCA0 M S)
    (d f : M → Bool) (hd : bitSet d ∈ S) (hf : bitSet f ∈ S)
    (a : M) (ha : 0 < a) (hret : MarkedReturns d f a) :
    IsCodedFun M S (next hRCA d f hd hf a ha hret) := by
  have hP : ∀ j : Fin 2, (![bitSet d, bitSet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hd
    · exact hf
  apply hRCA.1.isCodedFun_of_isSigma0 nextGraphFormula isSigma0_nextGraphFormula
    ![a] ![bitSet d, bitSet f] hP (next hRCA d f hd hf a ha hret)
  intro p b
  simp only [nextGraphFormula, L2Formula.holds_and, L2Formula.holds_bdAllLt,
    L2Formula.holds_not, holds_returnStepFormula_iff, L2Term.eval_var]
  change (ReturnStep d f a p b ∧ ∀ c < b, ¬ ReturnStep d f a p c) ↔ _
  have hn := next_spec hRCA d f hd hf a ha hret p
  constructor
  · rintro ⟨hb, hmin⟩
    apply le_antisymm
    · by_contra h
      exact hn.2 b (not_le.mp h) hb
    · by_contra h
      exact hmin _ (not_le.mp h) hn.1
  · intro h
    simpa only [h] using hn

def affineRange (u : M → M) (a : M) : Set M :=
  {t | ∃ i : M, t = a + u (i + 1)}

theorem affineRange_mem (hRCA : ModelsRCA0 M S)
    (u : M → M) (hu : IsCodedFun M S u) (hge : ∀ i, i ≤ u i) (a : M) :
    affineRange u a ∈ S := by
  let φ : L2Formula 2 1 := .bdExLe (.var 1) (.bdExLe (.var 1)
    (.and (mPairMemFormula 0 (.add (.var 2) .one) (.var 3))
      (.eq (.var 1) (.add (.var 0) (.var 3)))))
  have hφ : φ.IsSigma0 := .bdExLe _ (.bdExLe _
    (.and (isSigma0_mPairMemFormula _ _ _) (.eq _ _)))
  have hev (t : M) : φ.Holds (Fin.snoc ![a] t) ![codedGraph u] ↔
      t ∈ affineRange u a := by
    simp only [φ, L2Formula.holds_bdExLe, L2Formula.holds_and,
      L2Formula.holds_eq, holds_mPairMemFormula_iff hRCA.1.1,
      L2Term.eval_var, L2Term.eval_add, L2Term.eval_one]
    change (∃ i ≤ t, ∃ b ≤ t, mPair (i + 1) b ∈ codedGraph u ∧ t = a + b) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1]
    constructor
    · rintro ⟨i, _, b, _, hib, ht⟩
      exact ⟨i, by rwa [← hib] at ht⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (le_of_lt (ExpArith.lt_add_one i)).trans ((hge (i + 1)).trans le_add_self),
        u (i + 1), le_add_self, rfl, rfl⟩
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 φ hφ ![a] ![codedGraph u]
    (fun j ↦ by fin_cases j; exact hu)
  convert hc using 1
  ext t
  exact (hev t).symm

end Affine

theorem affine_extraction (hRCA : ModelsRCA0 M S)
    (d f : M → Bool) (hd : bitSet d ∈ S) (hf : bitSet f ∈ S)
    (a : M) (ha : 0 < a) (hret : MarkedReturns d f a) :
    ∃ H ∈ S, Unbounded H ∧ Homogeneous d H (f a) := by
  let g := Affine.next hRCA d f hd hf a ha hret
  have hg : IsCodedFun M S g := Affine.isCodedFun_next hRCA d f hd hf a ha hret
  have hgt (p : M) : p < g p := (Affine.next_spec hRCA d f hd hf a ha hret p).1.1
  let u := Affine.iterate hRCA g hg
  have hu : IsCodedFun M S u := Affine.isCodedFun_iterate hRCA g hg
  have hge (i : M) : i ≤ u i := Affine.iterate_ge_id hRCA g hg hgt i
  have hmono : StrictMono u := Affine.iterate_strictMono hRCA g hg hgt
  have hstep (i : M) : Affine.ReturnStep d f a (u i) (u (i + 1)) := by
    change Affine.ReturnStep d f a (u i) (Affine.iterate hRCA g hg (i + 1))
    rw [Affine.iterate_succ]
    exact (Affine.next_spec hRCA d f hd hf a ha hret (u i)).1
  let H := Affine.affineRange u a
  have hHS : H ∈ S := Affine.affineRange_mem hRCA u hu hge a
  refine ⟨H, hHS, ?_, ?_, ?_, ?_⟩
  · intro B
    refine ⟨a + u (B + 1), ⟨B, rfl⟩, ?_⟩
    exact lt_of_lt_of_le (ExpArith.lt_add_one B) ((hge (B + 1)).trans le_add_self)
  · rintro x ⟨i, rfl⟩
    exact lt_of_lt_of_le ha le_self_add
  · rintro x ⟨i, rfl⟩
    have haL : a ≤ 2 * a + u i := by
      calc
        a ≤ a + a := le_self_add
        _ = 2 * a := (two_mul a).symm
        _ ≤ 2 * a + u i := le_self_add
    rw [add_comm a]
    exact (hstep i).2.1 a haL ha
  · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy
    have hij : i < j := by
      by_contra hn
      have hji : j ≤ i := not_lt.mp hn
      have hle : a + u (j + 1) ≤ a + u (i + 1) :=
        add_le_add (le_refl a) (hmono.monotone (add_le_add hji (le_refl 1)))
      exact (not_lt_of_ge hle) hxy
    have hprior : u (i + 1) ≤ u j :=
      hmono.monotone (ExpArith.add_one_le_iff.mpr hij)
    have hpos : 0 < 2 * a + u (i + 1) :=
      lt_of_lt_of_le (mul_pos ExpArith.two_pos ha) le_self_add
    calc
      d ((a + u (i + 1)) + (a + u (j + 1))) =
          d (u (j + 1) + (2 * a + u (i + 1))) := congrArg d (by ring)
      _ = f (2 * a + u (i + 1)) :=
        (hstep j).2.1 _ (add_le_add (le_refl (2 * a)) hprior) hpos
      _ = f a := by
        rw [add_comm (2 * a)]
        exact (hstep i).2.2

end BoundedHindman
