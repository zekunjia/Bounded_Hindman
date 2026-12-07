import Bounded_Hindman.ArithmeticClosure

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure TernaryPowerData (M : Type*) [ExpArith M] where
  pow3 : M → M
  pow3_zero : pow3 0 = 1
  pow3_succ : ∀ n, pow3 (n + 1) = 3 * pow3 n
  pow3_add : ∀ a b, pow3 (a + b) = pow3 a * pow3 b
  pow3_pos : ∀ n, 0 < pow3 n
  pow3_strictMono : StrictMono pow3
  lt_pow3 : ∀ n, n < pow3 n

def TripleTrace (K c n : M) : Prop :=
  seqAt K c 0 = 1 ∧ ∀ i < n, seqAt K c (i + 1) = 3 * seqAt K c i

def tripleStepFormula : L2Formula 3 0 :=
  .eq (.var (Fin.last 2)) (.mul (.natLit 3) (.var (Fin.last 1).castSucc))

theorem exists_tripleTrace (hRCA : ModelsRCA0 M S) (n : M) :
    ∃ K c : M, TripleTrace K c n := by
  obtain ⟨K, c, _, h0, hs⟩ := ModelsISigma.exists_primRec_trace
    hRCA.1.1 hRCA.2 tripleStepFormula (.eq _ _) Fin.elim0 Fin.elim0
    (fun j ↦ Fin.elim0 j) 1 n (fun i _ s ↦ ⟨3 * s, by
      simp only [tripleStepFormula, L2Formula.holds_eq, L2Term.eval_var,
        L2Term.eval_mul, L2Term.eval_natLit, Fin.snoc_last, Fin.snoc_castSucc,
        Nat.cast_ofNat]⟩)
  refine ⟨K, c, h0, fun i hi ↦ ?_⟩
  simpa only [tripleStepFormula, L2Formula.holds_eq, L2Term.eval_var,
    L2Term.eval_mul, L2Term.eval_natLit, Fin.snoc_last, Fin.snoc_castSucc,
    Nat.cast_ofNat] using hs i hi

def seqSameAtFormula {m k : ℕ} (tK tc tL td ti : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 tK)
    (.and (seqAtEqFormula tK.lift tc.lift ti.lift (.var (Fin.last m)))
      (seqAtEqFormula tL.lift td.lift ti.lift (.var (Fin.last m))))

theorem isSigma0_seqSameAtFormula {m k : ℕ} (tK tc tL td ti : L2Term m) :
    (seqSameAtFormula (k := k) tK tc tL td ti).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))

theorem holds_seqSameAtFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (tK tc tL td ti : L2Term m) (v : Fin m → M) (P : Fin k → Set M) :
    (seqSameAtFormula tK tc tL td ti).Holds v P ↔
      seqAt (tK.eval v) (tc.eval v) (ti.eval v) =
        seqAt (tL.eval v) (td.eval v) (ti.eval v) := by
  simp only [seqSameAtFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_lift,
    L2Term.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨a, _, ha, hb⟩
    exact ha.trans hb.symm
  · intro h
    exact ⟨_, seqAt_lt hI0 _ _ _, rfl, h.symm⟩

theorem tripleTrace_unique (hI0 : ModelsISigma 0 M S) {K c L d n : M}
    (hc : TripleTrace K c n) (hd : TripleTrace L d n) :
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
  exact (hev i).mp (hI0 φ (.of_isSigma0 hφ) v Fin.elim0 (fun j ↦ Fin.elim0 j)
    h0 hsucc i) hi

theorem TripleTrace.restrict {K c n i : M} (hc : TripleTrace K c n) (hi : i ≤ n) :
    TripleTrace K c i :=
  ⟨hc.1, fun j hj ↦ hc.2 j (lt_of_lt_of_le hj hi)⟩

noncomputable def pow3 (hRCA : ModelsRCA0 M S) (n : M) : M :=
  seqAt (Classical.choose (exists_tripleTrace hRCA n))
    (Classical.choose (Classical.choose_spec (exists_tripleTrace hRCA n))) n

theorem pow3_eq_trace (hRCA : ModelsRCA0 M S) {K c n : M}
    (hc : TripleTrace K c n) : pow3 hRCA n = seqAt K c n := by
  exact tripleTrace_unique hRCA.1.1
    (Classical.choose_spec (Classical.choose_spec (exists_tripleTrace hRCA n))) hc n le_rfl

@[simp] theorem pow3_zero (hRCA : ModelsRCA0 M S) : pow3 hRCA 0 = 1 := by
  obtain ⟨K, c, hc⟩ := exists_tripleTrace hRCA 0
  exact (pow3_eq_trace hRCA hc).trans hc.1

theorem pow3_succ (hRCA : ModelsRCA0 M S) (n : M) :
    pow3 hRCA (n + 1) = 3 * pow3 hRCA n := by
  obtain ⟨K, c, hc⟩ := exists_tripleTrace hRCA (n + 1)
  rw [pow3_eq_trace hRCA hc,
    pow3_eq_trace hRCA (hc.restrict (le_of_lt (ExpArith.lt_add_one n)))]
  exact hc.2 n (ExpArith.lt_add_one n)

def tripleTraceFormula {m k : ℕ} (tK tc tn : L2Term m) : L2Formula m k :=
  .and (seqAtEqFormula tK tc .zero .one)
    (.bdAllLt tn
      (.bdExLt (.exp2 tK.lift)
        (.and
          (seqAtEqFormula tK.lift.lift tc.lift.lift
            (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1))))
          (seqAtEqFormula tK.lift.lift tc.lift.lift
            (.add (.var (Fin.last m).castSucc) .one)
            (.mul (.natLit 3) (.var (Fin.last (m + 1))))))))

theorem isSigma0_tripleTraceFormula {m k : ℕ} (tK tc tn : L2Term m) :
    (tripleTraceFormula (k := k) tK tc tn).IsSigma0 :=
  .and (isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (isSigma0_seqAtEqFormula _ _ _ _))))

theorem holds_tripleTraceFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (tK tc tn : L2Term m) (v : Fin m → M) (P : Fin k → Set M) :
    (tripleTraceFormula tK tc tn).Holds v P ↔
      TripleTrace (tK.eval v) (tc.eval v) (tn.eval v) := by
  simp only [tripleTraceFormula, L2Formula.holds_and, L2Formula.holds_bdAllLt,
    L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2,
    L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero, L2Term.eval_one,
    L2Term.eval_add, L2Term.eval_mul, L2Term.eval_natLit,
    Fin.snoc_last, Fin.snoc_castSucc, Nat.cast_ofNat]
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨h0, fun i hi ↦ ?_⟩
    obtain ⟨a, _, ha, hnext⟩ := hs i hi
    exact hnext.trans (congrArg (fun x : M ↦ 3 * x) ha.symm)
  · rintro ⟨h0, hs⟩
    exact ⟨h0, fun i hi ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, hs i hi⟩⟩

def pow3GraphFormula : L2Formula 2 0 :=
  (L2Formula.and
    (tripleTraceFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc))
    (seqAtEqFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc) (.var (1 : Fin 2).castSucc.castSucc))).ex.ex

def pow3NeGraphFormula : L2Formula 2 0 :=
  (L2Formula.and
    (tripleTraceFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc))
    (.not (seqAtEqFormula (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
      (.var (0 : Fin 2).castSucc.castSucc) (.var (1 : Fin 2).castSucc.castSucc)))).ex.ex

theorem isSigma1_pow3GraphFormula : pow3GraphFormula.IsSigma 1 :=
  .ex (.ex_isSigma0 (.and (isSigma0_tripleTraceFormula _ _ _)
    (isSigma0_seqAtEqFormula _ _ _ _)))

theorem isSigma1_pow3NeGraphFormula : pow3NeGraphFormula.IsSigma 1 :=
  .ex (.ex_isSigma0 (.and (isSigma0_tripleTraceFormula _ _ _)
    (isSigma0_seqAtEqFormula _ _ _ _).not))

theorem holds_pow3GraphFormula_iff (hRCA : ModelsRCA0 M S) (v : Fin 2 → M) :
    pow3GraphFormula.Holds v Fin.elim0 ↔ pow3 hRCA (v 0) = v 1 := by
  simp only [pow3GraphFormula, L2Formula.holds_ex, L2Formula.holds_and,
    holds_tripleTraceFormula_iff hRCA.1.1, holds_seqAtEqFormula_iff hRCA.1.1,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨K, c, hc, hval⟩
    exact (pow3_eq_trace hRCA hc).trans hval
  · intro h
    obtain ⟨K, c, hc⟩ := exists_tripleTrace hRCA (v 0)
    exact ⟨K, c, hc, (pow3_eq_trace hRCA hc).symm.trans h⟩

theorem holds_pow3NeGraphFormula_iff (hRCA : ModelsRCA0 M S) (v : Fin 2 → M) :
    pow3NeGraphFormula.Holds v Fin.elim0 ↔ pow3 hRCA (v 0) ≠ v 1 := by
  simp only [pow3NeGraphFormula, L2Formula.holds_ex, L2Formula.holds_and,
    L2Formula.holds_not, holds_tripleTraceFormula_iff hRCA.1.1,
    holds_seqAtEqFormula_iff hRCA.1.1, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨K, c, hc, hval⟩ h
    exact hval ((pow3_eq_trace hRCA hc).symm.trans h)
  · intro h
    obtain ⟨K, c, hc⟩ := exists_tripleTrace hRCA (v 0)
    exact ⟨K, c, hc, fun hval ↦ h ((pow3_eq_trace hRCA hc).trans hval)⟩

theorem isCodedFun_pow3 (hRCA : ModelsRCA0 M S) : IsCodedFun M S (pow3 hRCA) := by
  obtain ⟨ψ, hψ, hψeval⟩ :=
    L2Formula.exists_isPi_iff_not_of_isSigma isSigma1_pow3NeGraphFormula
  refine hRCA.1.isCodedFun_of_delta1 pow3GraphFormula ψ isSigma1_pow3GraphFormula hψ
    Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) (pow3 hRCA) ?_ ?_
  · intro x y
    simpa [Fin.snoc] using holds_pow3GraphFormula_iff hRCA
      (Fin.snoc (Fin.snoc Fin.elim0 x) y)
  · intro x y
    rw [hψeval M _ Fin.elim0, holds_pow3GraphFormula_iff hRCA,
      holds_pow3NeGraphFormula_iff hRCA]
    exact not_not.symm

theorem lt_pow3 (hRCA : ModelsRCA0 M S) (n : M) : n < pow3 hRCA n := by
  let G : Set M := codedGraph (pow3 hRCA)
  have hG : G ∈ S := isCodedFun_pow3 hRCA
  let φ : L2Formula 1 1 :=
    (L2Formula.imp
      (mPairMemFormula 0 (.var (Fin.last 0).castSucc) (.var (Fin.last 1)))
      (.lt (.var (Fin.last 0).castSucc) (.var (Fin.last 1)))).all
  have hφ : φ.IsPi 1 :=
    .all_isSigma0 (.imp (isSigma0_mPairMemFormula _ _ _) (.lt _ _))
  have hev (i : M) : φ.Holds (Fin.snoc Fin.elim0 i) ![G] ↔ i < pow3 hRCA i := by
    simp only [φ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_lt,
      holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, G,
      pair_mem_codedGraph_iff hRCA.1.1]
    exact ⟨fun h ↦ h _ rfl, fun h y hy ↦ hy ▸ h⟩
  have hbase : φ.Holds (Fin.snoc Fin.elim0 0) ![G] := by
    apply (hev 0).mpr
    rw [pow3_zero]
    exact zero_lt_one
  have hstep : ∀ i : M, φ.Holds (Fin.snoc Fin.elim0 i) ![G] →
      φ.Holds (Fin.snoc Fin.elim0 (i + 1)) ![G] := by
    intro i hi
    have ih := (hev i).mp hi
    apply (hev (i + 1)).mpr
    rw [pow3_succ]
    have h13 : (1 : M) < 3 := by norm_num
    have hp : 0 < pow3 hRCA i := lt_of_le_of_lt zero_le ih
    have hmul : pow3 hRCA i < 3 * pow3 hRCA i := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right h13 hp
    exact lt_of_le_of_lt (ExpArith.add_one_le_iff.mpr ih) hmul
  have hIP : ModelsIPi 1 M S :=
    (modelsISigma_one_iff_modelsIPi_one hRCA.1.1).mp hRCA.2
  exact (hev n).mp (hIP φ hφ Fin.elim0 ![G]
    (fun j ↦ by fin_cases j; exact hG) hbase hstep n)

theorem pow3_pos (hRCA : ModelsRCA0 M S) (n : M) : 0 < pow3 hRCA n :=
  lt_of_le_of_lt zero_le (lt_pow3 hRCA n)

theorem pow3_add (hRCA : ModelsRCA0 M S) (a b : M) :
    pow3 hRCA (a + b) = pow3 hRCA a * pow3 hRCA b := by
  let G : Set M := codedGraph (pow3 hRCA)
  have hG : G ∈ S := isCodedFun_pow3 hRCA
  let ta : L2Term 5 := .var (0 : Fin 2).castSucc.castSucc.castSucc
  let tA : L2Term 5 := .var (1 : Fin 2).castSucc.castSucc.castSucc
  let tn : L2Term 5 := .var (Fin.last 2).castSucc.castSucc
  let ty : L2Term 5 := .var (Fin.last 3).castSucc
  let tz : L2Term 5 := .var (Fin.last 4)
  let φ : L2Formula 3 1 :=
    (L2Formula.imp (mPairMemFormula 0 tn ty)
      (.imp (mPairMemFormula 0 (.add ta tn) tz) (.eq tz (.mul tA ty)))).all.all
  have hφ : φ.IsPi 1 :=
    .all (.all_isSigma0 (.imp (isSigma0_mPairMemFormula _ _ _)
      (.imp (isSigma0_mPairMemFormula _ _ _) (.eq _ _))))
  let v : Fin 2 → M := ![a, pow3 hRCA a]
  have hev (i : M) : φ.Holds (Fin.snoc v i) ![G] ↔
      pow3 hRCA (a + i) = pow3 hRCA a * pow3 hRCA i := by
    simp only [φ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_eq,
      holds_mPairMemFormula_iff hRCA.1.1, ta, tA, tn, ty, tz,
      L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      G, pair_mem_codedGraph_iff hRCA.1.1, v]
    exact ⟨fun h ↦ h _ _ rfl rfl, fun h y z hy hz ↦ by rw [← hy, ← hz]; exact h⟩
  have hbase : φ.Holds (Fin.snoc v 0) ![G] := by
    apply (hev 0).mpr
    rw [add_zero, pow3_zero, mul_one]
  have hstep : ∀ i : M, φ.Holds (Fin.snoc v i) ![G] →
      φ.Holds (Fin.snoc v (i + 1)) ![G] := by
    intro i hi
    apply (hev (i + 1)).mpr
    rw [← add_assoc, pow3_succ, (hev i).mp hi, pow3_succ]
    ring
  have hIP : ModelsIPi 1 M S :=
    (modelsISigma_one_iff_modelsIPi_one hRCA.1.1).mp hRCA.2
  exact (hev b).mp (hIP φ hφ v ![G]
    (fun j ↦ by fin_cases j; exact hG) hbase hstep b)

theorem pow3_strictMono (hRCA : ModelsRCA0 M S) : StrictMono (pow3 hRCA) := by
  intro a b hab
  obtain ⟨d, hd⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hab)
  have hde : (1 : M) ≤ 1 + d := le_self_add
  have hlt : (1 : M) < pow3 hRCA (1 + d) :=
    lt_of_le_of_lt hde (lt_pow3 hRCA (1 + d))
  calc
    pow3 hRCA a = pow3 hRCA a * 1 := (mul_one _).symm
    _ < pow3 hRCA a * pow3 hRCA (1 + d) :=
      mul_lt_mul_of_pos_left hlt (pow3_pos hRCA a)
    _ = pow3 hRCA b := by rw [← pow3_add, ← add_assoc, ← hd]

noncomputable def ternaryPowerData (hRCA : ModelsRCA0 M S) : TernaryPowerData M where
  pow3 := pow3 hRCA
  pow3_zero := pow3_zero hRCA
  pow3_succ := pow3_succ hRCA
  pow3_add := pow3_add hRCA
  pow3_pos := pow3_pos hRCA
  pow3_strictMono := pow3_strictMono hRCA
  lt_pow3 := lt_pow3 hRCA

theorem isCodedFun_ternaryPowerData (hRCA : ModelsRCA0 M S) :
    IsCodedFun M S (ternaryPowerData hRCA).pow3 := isCodedFun_pow3 hRCA

end BoundedHindman
