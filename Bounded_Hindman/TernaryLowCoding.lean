import Bounded_Hindman.TernaryLow

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

private theorem two_lt_three : (2 : M) < 3 := by
  convert ExpArith.lt_add_one (2 : M) using 1; norm_num

private theorem three_pos : (0 : M) < 3 := lt_trans ExpArith.two_pos two_lt_three

theorem suffixTwo_mod_three (q : M) : modM (3 * q + 2) (3 : M) = 2 :=
  (divM_eq_and_modM_eq (by rfl) (two_lt_three (M := M))).2

theorem suffixOne_mod_three (q : M) : modM (3 * q + 1) (3 : M) = 1 := by
  have h1 : (1 : M) < 3 := lt_trans
    (by convert ExpArith.lt_add_one (1 : M) using 1; norm_num) two_lt_three
  exact (divM_eq_and_modM_eq (by rfl) h1).2

def lowGraphFormula : L2Formula 2 1 :=
  .or (.and (.eq (.var 0) .zero) (.eq (.var 1) .zero))
    (.and (.lt .zero (.var 0))
      (.and (.le (.var 1) (.var 0))
        (.and powerDividesFormula
          (.bdAllLe (.var 0)
            (.imp (.lt (.var 1) (.var 2))
              ((powerDividesFormula.renameVars ![0, 2]).not))))))

theorem isSigma0_lowGraphFormula : lowGraphFormula.IsSigma0 :=
  .or (.and (.eq _ _) (.eq _ _))
    (.and (.lt _ _) (.and (.le _ _)
      (.and isSigma0_powerDividesFormula
        (.bdAllLe _ (.imp (.lt _ _) (isSigma0_powerDividesFormula.renameVars _).not)))))

theorem holds_lowGraphFormula_iff (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x a : M) :
    lowGraphFormula.Holds ![x, a] ![codedGraph p.pow3] ↔ low hRCA p hp x = a := by
  by_cases hx : 0 < x
  · have hx0 : x ≠ 0 := ne_of_gt hx
    have hvec (b : M) :
        Fin.snoc ![x, a] b ∘ (![0, 2] : Fin 2 → Fin 3) = ![x, b] := by
      ext j
      fin_cases j <;> rfl
    simp only [lowGraphFormula, L2Formula.holds_or, L2Formula.holds_and,
      L2Formula.holds_eq, L2Formula.holds_lt, L2Formula.holds_le,
      L2Formula.holds_bdAllLe, L2Formula.holds_imp, L2Formula.holds_not,
      L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_zero, hvec]
    change ((x = 0 ∧ a = 0) ∨ (0 < x ∧ a ≤ x ∧
      powerDividesFormula.Holds ![x, a] ![codedGraph p.pow3] ∧
      ∀ b ≤ x, a < b → ¬ powerDividesFormula.Holds ![x, b] ![codedGraph p.pow3])) ↔ _
    simp only [hx0, hx, false_and, false_or, true_and,
      holds_powerDividesFormula_iff hRCA p hx]
    constructor
    · rintro ⟨hax, hdiv, hmax⟩
      apply le_antisymm
      · by_contra hlt
        exact hmax (low hRCA p hp x) (low_le hRCA p hp x) (not_le.mp hlt)
          (low_spec hRCA p hp hx).2.1
      · by_contra hlt
        exact (low_spec hRCA p hp hx).2.2 a hax (not_le.mp hlt) hdiv
    · intro h
      simpa only [h] using low_spec hRCA p hp hx
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) zero_le
    subst x
    simp [lowGraphFormula, low_zero, eq_comm]

theorem low_isCodedFun (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) :
    IsCodedFun M S (low hRCA p hp) := by
  have hP : ∀ j : Fin 1, (![codedGraph p.pow3] : Fin 1 → Set M) j ∈ S := by
    intro j
    fin_cases j
    exact hp
  apply hRCA.1.isCodedFun_of_isSigma0 lowGraphFormula isSigma0_lowGraphFormula
    Fin.elim0 ![codedGraph p.pow3] hP (low hRCA p hp)
  intro x a
  have hvec : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) x) a = ![x, a] := by
    ext j
    fin_cases j <;> rfl
  rw [hvec]
  exact holds_lowGraphFormula_iff hRCA p hp x a

def lowPhaseFormula : L2Formula 1 1 :=
  .and (.lt .zero (.var 0))
    (.bdExLe (.var 0) (.bdExLe (.var 0)
      (.and (ExpArith.mPairMemFormula 0 (.var 1) (.var 2))
        (.bdExLe (.var 0)
          (.eq (.var 0)
            (.mul (.var 2) (.add (.mul (.natLit 3) (.var 3)) (.natLit 2))))))))

theorem isSigma0_lowPhaseFormula : lowPhaseFormula.IsSigma0 :=
  .and (.lt _ _) (.bdExLe _ (.bdExLe _
    (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.bdExLe _ (.eq _ _)))))

@[simp] theorem lowPhase_zero (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) :
    lowPhase hRCA p hp 0 = false := by
  have hq : lowQuotient hRCA p hp 0 = 0 :=
    le_antisymm (lowQuotient_le hRCA p hp 0) zero_le
  have hm : modM (0 : M) 3 = 0 :=
    (divM_eq_and_modM_eq (a := 0) (b := 3) (q := 0) (r := 0)
      (by simp) (three_pos (M := M))).2
  simp [lowPhase, hq, hm, ne_of_lt (ExpArith.two_pos (M := M))]

theorem holds_lowPhaseFormula_iff (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) :
    lowPhaseFormula.Holds ![x] ![codedGraph p.pow3] ↔ lowPhase hRCA p hp x = true := by
  have hraw : lowPhaseFormula.Holds ![x] ![codedGraph p.pow3] ↔
      0 < x ∧ ∃ a ≤ x, ∃ v ≤ x, p.pow3 a = v ∧
        ∃ q ≤ x, x = v * (3 * q + 2) := by
    simp only [lowPhaseFormula, L2Formula.holds_and, L2Formula.holds_lt,
      L2Formula.holds_bdExLe, L2Formula.holds_eq,
      ExpArith.holds_mPairMemFormula_iff hRCA.1.1,
      L2Term.eval_var, L2Term.eval_zero, L2Term.eval_mul, L2Term.eval_add,
      L2Term.eval_natLit, Nat.cast_ofNat]
    change (0 < x ∧ ∃ a ≤ x, ∃ v ≤ x,
      ExpArith.mPair a v ∈ codedGraph p.pow3 ∧
        ∃ q ≤ x, x = v * (3 * q + 2)) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1]
  rw [hraw]
  constructor
  · rintro ⟨hx, a, _, v, _, hpv, q, _, hxrep⟩
    have hmod : modM (3 * q + 2) (3 : M) ≠ 0 := by
      rw [suffixTwo_mod_three]
      exact ne_of_gt ExpArith.two_pos
    have hrep : x = p.pow3 a * (3 * q + 2) := by rwa [← hpv] at hxrep
    have hq := lowQuotient_eq_of_rep hRCA p hp hx hrep hmod
    simp [lowPhase, hq, suffixTwo_mod_three]
  · intro hphase
    have hx : 0 < x := by
      by_contra h
      have hx0 : x = 0 := le_antisymm (not_lt.mp h) zero_le
      simp only [hx0, lowPhase_zero, Bool.false_eq_true] at hphase
    have hm : modM (lowQuotient hRCA p hp x) 3 = 2 := by
      simpa only [lowPhase, decide_eq_true_eq] using hphase
    let q : M := divM (lowQuotient hRCA p hp x) 3
    have hqrep : 3 * q + 2 = lowQuotient hRCA p hp x := by
      simpa only [q, hm] using
        mul_divM_add_modM hRCA.1.1 (a := lowQuotient hRCA p hp x) (three_pos (M := M))
    have hrep : x = p.pow3 (low hRCA p hp x) * (3 * q + 2) := by
      rw [hqrep]
      exact lowQuotient_spec hRCA p hp hx
    have hpbound : p.pow3 (low hRCA p hp x) ≤ x :=
      (powerDivides_bounds p hx hrep).1
    have hqbound : q ≤ x :=
      (divM_le hRCA.1.1 (three_pos (M := M))).trans (lowQuotient_le hRCA p hp x)
    exact ⟨hx, low hRCA p hp x, low_le hRCA p hp x,
      p.pow3 (low hRCA p hp x), hpbound, rfl, q, hqbound, hrep⟩

theorem lowPhase_bitSet_mem (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) :
    bitSet (lowPhase hRCA p hp) ∈ S := by
  have hP : ∀ j : Fin 1, (![codedGraph p.pow3] : Fin 1 → Set M) j ∈ S := by
    intro j
    fin_cases j
    exact hp
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 lowPhaseFormula isSigma0_lowPhaseFormula
    Fin.elim0 ![codedGraph p.pow3] hP
  convert hc using 1
  ext x
  have hvec : Fin.snoc (Fin.elim0 : Fin 0 → M) x = ![x] := by
    ext j
    fin_cases j
    rfl
  change (lowPhase hRCA p hp x = true) ↔
    lowPhaseFormula.Holds (Fin.snoc Fin.elim0 x) ![codedGraph p.pow3]
  rw [hvec]
  exact (holds_lowPhaseFormula_iff hRCA p hp x).symm

end BoundedHindman
