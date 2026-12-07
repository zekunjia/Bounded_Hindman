import Bounded_Hindman.ModelPrinciples
import Bounded_Hindman.TernaryPower

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

private theorem three_pos_model : (0 : M) < 3 := by
  have h : (0 : M) < (2 : M) + 1 := lt_trans ExpArith.two_pos (ExpArith.lt_add_one 2)
  convert h using 1; norm_num

def PowerDivides (p : TernaryPowerData M) (a x : M) : Prop :=
  ∃ q : M, x = p.pow3 a * q

theorem PowerDivides.mono_exp (p : TernaryPowerData M)
    {a b x : M} (hab : a ≤ b) (hbx : PowerDivides p b x) :
    PowerDivides p a x := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hab
  obtain ⟨q, hq⟩ := hbx
  exact ⟨p.pow3 t * q, by rw [hq, p.pow3_add, mul_assoc]⟩

theorem powerDivides_bounds (p : TernaryPowerData M) {a x q : M}
    (hx : 0 < x) (heq : x = p.pow3 a * q) :
    p.pow3 a ≤ x ∧ q ≤ x ∧ a ≤ x := by
  have hq : 0 < q := by
    by_contra hn
    have hz : q = 0 := le_antisymm (not_lt.mp hn) zero_le
    rw [hz, mul_zero] at heq
    exact (ne_of_gt hx) heq
  have hq1 : 1 ≤ q := by
    simpa only [zero_add] using (ExpArith.add_one_le_iff.mpr hq)
  have hp1 : 1 ≤ p.pow3 a := by
    simpa only [zero_add] using (ExpArith.add_one_le_iff.mpr (p.pow3_pos a))
  have hp_le : p.pow3 a ≤ x := by
    rw [heq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 (show 0 ≤ p.pow3 a from zero_le)
  have hq_le : q ≤ x := by
    rw [heq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp1 (show 0 ≤ q from zero_le)
  exact ⟨hp_le, hq_le, (le_of_lt (p.lt_pow3 a)).trans hp_le⟩

def powerDividesFormula : L2Formula 2 1 :=
  .bdExLe (.var 0)
    (.and (ExpArith.mPairMemFormula 0 (.var 1) (.var 2))
      (.bdExLe (.var 0) (.eq (.var 0) (.mul (.var 2) (.var 3)))))

theorem isSigma0_powerDividesFormula : powerDividesFormula.IsSigma0 :=
  .bdExLe _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
    (.bdExLe _ (.eq _ _)))

theorem holds_powerDividesFormula_iff (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) {x : M} (hx : 0 < x) (a : M) :
    powerDividesFormula.Holds ![x, a] ![codedGraph p.pow3] ↔ PowerDivides p a x := by
  simp only [powerDividesFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    L2Formula.holds_eq, L2Term.eval_var, L2Term.eval_mul,
    ExpArith.holds_mPairMemFormula_iff hRCA.1.1]
  change (∃ v ≤ x, ExpArith.mPair a v ∈ codedGraph p.pow3 ∧
    ∃ q ≤ x, x = v * q) ↔ _
  simp only [pair_mem_codedGraph_iff hRCA.1.1]
  constructor
  · rintro ⟨v, _, hv, q, _, hq⟩
    exact ⟨q, by rwa [← hv] at hq⟩
  · rintro ⟨q, hq⟩
    obtain ⟨hp, hqq, _⟩ := powerDivides_bounds p hx hq
    exact ⟨p.pow3 a, hp, rfl, q, hqq, hq⟩

theorem exists_low_exponent (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    (x : M) (hx : 0 < x) :
    ∃ a ≤ x, PowerDivides p a x ∧
      ∀ b ≤ x, a < b → ¬ PowerDivides p b x := by
  have hpar : ∀ j : Fin 1, (![codedGraph p.pow3] : Fin 1 → Set M) j ∈ S := by
    intro j
    fin_cases j
    exact hp
  have hex : ∃ a < x + 1,
      powerDividesFormula.Holds (Fin.snoc ![x] a) ![codedGraph p.pow3] := by
    refine ⟨0, lt_of_le_of_lt zero_le (ExpArith.lt_add_one x), ?_⟩
    apply (holds_powerDividesFormula_iff hRCA p hx 0).mpr
    exact ⟨x, by rw [p.pow3_zero, one_mul]⟩
  obtain ⟨a, ha, hdiv, hmax⟩ := exists_greatest_sigma0 hRCA.1.1
    powerDividesFormula isSigma0_powerDividesFormula ![x] ![codedGraph p.pow3]
    hpar (x + 1) hex
  refine ⟨a, ExpArith.lt_add_one_iff.mp ha,
    (holds_powerDividesFormula_iff hRCA p hx a).mp hdiv, ?_⟩
  intro b hb hab hdb
  exact hmax b (ExpArith.lt_add_one_iff.mpr hb) hab
    ((holds_powerDividesFormula_iff hRCA p hx b).mpr hdb)

noncomputable def low (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) : M :=
  if hx : 0 < x then Classical.choose (exists_low_exponent hRCA p hp x hx) else 0

theorem low_spec (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    low hRCA p hp x ≤ x ∧ PowerDivides p (low hRCA p hp x) x ∧
      ∀ b ≤ x, low hRCA p hp x < b → ¬ PowerDivides p b x := by
  simpa only [low, dite_eq_left hx] using
    Classical.choose_spec (exists_low_exponent hRCA p hp x hx)

@[simp] theorem low_zero (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) :
    low hRCA p hp 0 = 0 := by simp [low]

theorem low_le (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) :
    low hRCA p hp x ≤ x := by
  by_cases hx : 0 < x
  · exact (low_spec hRCA p hp hx).1
  · simp only [low, dite_eq_right hx]
    exact zero_le

theorem not_powerDivides_low_succ (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    ¬ PowerDivides p (low hRCA p hp x + 1) x := by
  intro hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hb := (powerDivides_bounds p hx hq).2.2
  exact (low_spec hRCA p hp hx).2.2 _ hb (ExpArith.lt_add_one _) ⟨q, hq⟩

theorem low_eq_of_divides_not_succ (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x a : M} (hx : 0 < x) (ha : PowerDivides p a x)
    (hna : ¬ PowerDivides p (a + 1) x) :
    low hRCA p hp x = a := by
  apply le_antisymm
  · by_contra hn
    exact hna (PowerDivides.mono_exp p
      (ExpArith.add_one_le_iff.mpr (not_le.mp hn)) (low_spec hRCA p hp hx).2.1)
  · by_contra hn
    exact not_powerDivides_low_succ hRCA p hp hx
      (PowerDivides.mono_exp p (ExpArith.add_one_le_iff.mpr (not_le.mp hn)) ha)

noncomputable def lowQuotient (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) : M :=
  divM x (p.pow3 (low hRCA p hp x))

theorem lowQuotient_spec (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    x = p.pow3 (low hRCA p hp x) * lowQuotient hRCA p hp x := by
  obtain ⟨q, hq⟩ := (low_spec hRCA p hp hx).2.1
  have heq : x = p.pow3 (low hRCA p hp x) * q + 0 := by simpa using hq
  have hd := (divM_eq_and_modM_eq heq (p.pow3_pos _)).1
  simpa only [lowQuotient, hd] using hq

theorem lowQuotient_le (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) :
    lowQuotient hRCA p hp x ≤ x :=
  divM_le hRCA.1.1 (p.pow3_pos _)

theorem modM_three_mul (q : M) : modM (3 * q) (3 : M) = 0 := by
  exact (divM_eq_and_modM_eq (by rw [add_zero]) (three_pos_model (M := M))).2

theorem lowQuotient_mod_ne_zero (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    modM (lowQuotient hRCA p hp x) 3 ≠ 0 := by
  intro hz
  have hq := mul_divM_add_modM hRCA.1.1
    (a := lowQuotient hRCA p hp x) (three_pos_model (M := M))
  rw [hz, add_zero] at hq
  apply not_powerDivides_low_succ hRCA p hp hx
  refine ⟨divM (lowQuotient hRCA p hp x) 3, ?_⟩
  calc
    x = p.pow3 (low hRCA p hp x) * lowQuotient hRCA p hp x :=
      lowQuotient_spec hRCA p hp hx
    _ = p.pow3 (low hRCA p hp x) * (3 * divM (lowQuotient hRCA p hp x) 3) :=
      congrArg (fun q ↦ p.pow3 (low hRCA p hp x) * q) hq.symm
    _ = _ := by rw [p.pow3_succ]; ring

theorem low_eq_of_mul_mod_ne_zero (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x a q : M} (hx : 0 < x) (heq : x = p.pow3 a * q)
    (hmod : modM q 3 ≠ 0) : low hRCA p hp x = a := by
  apply low_eq_of_divides_not_succ hRCA p hp hx ⟨q, heq⟩
  rintro ⟨r, hr⟩
  have hc : p.pow3 a * q = p.pow3 a * (3 * r) := by
    rw [← heq, hr, p.pow3_succ]
    ring
  have hq := ExpArith.mul_left_cancel_of_pos (p.pow3_pos a) hc
  exact hmod (hq ▸ modM_three_mul r)

theorem lowQuotient_eq_of_rep (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x a q : M} (hx : 0 < x) (heq : x = p.pow3 a * q)
    (hmod : modM q 3 ≠ 0) : lowQuotient hRCA p hp x = q := by
  have hlo := low_eq_of_mul_mod_ne_zero hRCA p hp hx heq hmod
  unfold lowQuotient
  rw [hlo]
  exact (divM_eq_and_modM_eq (by simpa using heq) (p.pow3_pos a)).1

theorem positive_lt_three_cases {d : M} (hd : 0 < d) (h3 : d < 3) :
    d = 1 ∨ d = 2 := by
  have h1 : 1 ≤ d := by simpa only [zero_add] using ExpArith.add_one_le_iff.mpr hd
  have h2 : d ≤ 2 := by
    apply ExpArith.lt_add_one_iff.mp
    convert h3 using 1; norm_num
  rcases eq_or_lt_of_le h1 with heq | hlt
  · exact Or.inl heq.symm
  · have h2' : 2 ≤ d := by
      convert ExpArith.add_one_le_iff.mpr hlt using 1; norm_num
    exact Or.inr (le_antisymm h2 h2')

theorem lowQuotient_mod_cases (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    modM (lowQuotient hRCA p hp x) 3 = 1 ∨
      modM (lowQuotient hRCA p hp x) 3 = 2 := by
  apply positive_lt_three_cases
  · exact lt_of_le_of_ne zero_le (Ne.symm (lowQuotient_mod_ne_zero hRCA p hp hx))
  · exact modM_lt hRCA.1.1 (three_pos_model (M := M))

noncomputable def lowPhase (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) : Bool := by
  classical
  exact decide (modM (lowQuotient hRCA p hp x) 3 = 2)

theorem lowPhase_eq_true_iff (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3) (x : M) :
    lowPhase hRCA p hp x = true ↔ modM (lowQuotient hRCA p hp x) 3 = 2 := by
  simp [lowPhase]

theorem lowQuotient_mod_eq_of_phase_eq (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x y : M} (hx : 0 < x) (hy : 0 < y)
    (hphase : lowPhase hRCA p hp x = lowPhase hRCA p hp y) :
    modM (lowQuotient hRCA p hp x) 3 = modM (lowQuotient hRCA p hp y) 3 := by
  rcases lowQuotient_mod_cases hRCA p hp hx with hx1 | hx2 <;>
    rcases lowQuotient_mod_cases hRCA p hp hy with hy1 | hy2
  · exact hx1.trans hy1.symm
  · simp [lowPhase, hx1, hy2] at hphase
  · simp [lowPhase, hx2, hy1] at hphase
  · exact hx2.trans hy2.symm

theorem modM_add_three_mul (hI0 : ModelsISigma 0 M S) (q t : M) :
    modM (q + 3 * t) 3 = modM q 3 := by
  have heq : q + 3 * t = 3 * (divM q 3 + t) + modM q 3 := by
    conv_lhs => lhs; rw [← mul_divM_add_modM hI0 (a := q) (three_pos_model (M := M))]
    ring
  exact (divM_eq_and_modM_eq heq (modM_lt hI0 (three_pos_model (M := M)))).2

theorem low_same_add (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x y : M} (hx : 0 < x) (hy : 0 < y)
    (hlo : low hRCA p hp x = low hRCA p hp y)
    (hphase : lowPhase hRCA p hp x = lowPhase hRCA p hp y) :
    low hRCA p hp (x + y) = low hRCA p hp y ∧
      lowPhase hRCA p hp (x + y) = !(lowPhase hRCA p hp y) := by
  let qx := lowQuotient hRCA p hp x
  let qy := lowQuotient hRCA p hp y
  have hxy : 0 < x + y := add_pos hx hy
  have heq : x + y = p.pow3 (low hRCA p hp y) * (qx + qy) := by
    calc
      x + y = p.pow3 (low hRCA p hp x) * qx + p.pow3 (low hRCA p hp y) * qy :=
        congrArg₂ (fun u v : M ↦ u + v) (lowQuotient_spec hRCA p hp hx)
          (lowQuotient_spec hRCA p hp hy)
      _ = _ := by rw [hlo]; ring
  have hm : modM qx 3 = modM qy 3 :=
    lowQuotient_mod_eq_of_phase_eq hRCA p hp hx hy hphase
  have hxdiv := mul_divM_add_modM hRCA.1.1 (a := qx) (three_pos_model (M := M))
  have hydiv := mul_divM_add_modM hRCA.1.1 (a := qy) (three_pos_model (M := M))
  rcases lowQuotient_mod_cases hRCA p hp hy with hy1 | hy2
  · have hx1 : modM qx 3 = 1 := hm.trans hy1
    have hsum : qx + qy = 3 * (divM qx 3 + divM qy 3) + 2 := by
      calc
        qx + qy = (3 * divM qx 3 + modM qx 3) +
            (3 * divM qy 3 + modM qy 3) := by rw [hxdiv, hydiv]
        _ = _ := by rw [hx1, hy1]; ring
    have h2lt3 : (2 : M) < 3 := by
      convert ExpArith.lt_add_one (2 : M) using 1; norm_num
    have hmod : modM (qx + qy) 3 = 2 := (divM_eq_and_modM_eq hsum h2lt3).2
    have hn : modM (qx + qy) 3 ≠ 0 := by rw [hmod]; exact ne_of_gt ExpArith.two_pos
    have hlow := low_eq_of_mul_mod_ne_zero hRCA p hp hxy heq hn
    have hquot := lowQuotient_eq_of_rep hRCA p hp hxy heq hn
    refine ⟨hlow, ?_⟩
    simp [lowPhase, hquot, hmod, hy1]
  · have hx2 : modM qx 3 = 2 := hm.trans hy2
    have hsum : qx + qy = 3 * (divM qx 3 + divM qy 3 + 1) + 1 := by
      calc
        qx + qy = (3 * divM qx 3 + modM qx 3) +
            (3 * divM qy 3 + modM qy 3) := by rw [hxdiv, hydiv]
        _ = _ := by rw [hx2, hy2]; ring
    have h1lt3 : (1 : M) < 3 := by
      have h12 := ExpArith.lt_add_one (1 : M)
      have h23 := ExpArith.lt_add_one (2 : M)
      norm_num at h12 h23 ⊢
    have hmod : modM (qx + qy) 3 = 1 := (divM_eq_and_modM_eq hsum h1lt3).2
    have hn : modM (qx + qy) 3 ≠ 0 := by rw [hmod]; exact one_ne_zero
    have hlow := low_eq_of_mul_mod_ne_zero hRCA p hp hxy heq hn
    have hquot := lowQuotient_eq_of_rep hRCA p hp hxy heq hn
    refine ⟨hlow, ?_⟩
    simp [lowPhase, hquot, hmod, hy2]

theorem low_add_of_lt (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x y : M} (hx : 0 < x) (hy : 0 < y)
    (hlo : low hRCA p hp x < low hRCA p hp y) :
    low hRCA p hp (x + y) = low hRCA p hp x ∧
      lowPhase hRCA p hp (x + y) = lowPhase hRCA p hp x := by
  obtain ⟨t, ht⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hlo)
  let qx := lowQuotient hRCA p hp x
  let qy := lowQuotient hRCA p hp y
  let r := p.pow3 t * qy
  have heq : x + y = p.pow3 (low hRCA p hp x) * (qx + 3 * r) := by
    calc
      x + y = p.pow3 (low hRCA p hp x) * qx + p.pow3 (low hRCA p hp y) * qy :=
        congrArg₂ (fun u v : M ↦ u + v) (lowQuotient_spec hRCA p hp hx)
          (lowQuotient_spec hRCA p hp hy)
      _ = _ := by rw [ht, p.pow3_add, p.pow3_succ]; dsimp only [r]; ring
  have hmod : modM (qx + 3 * r) 3 = modM qx 3 := modM_add_three_mul hRCA.1.1 qx r
  have hn : modM (qx + 3 * r) 3 ≠ 0 :=
    hmod ▸ lowQuotient_mod_ne_zero hRCA p hp hx
  have hxy : 0 < x + y := add_pos hx hy
  have hlow := low_eq_of_mul_mod_ne_zero hRCA p hp hxy heq hn
  have hquot := lowQuotient_eq_of_rep hRCA p hp hxy heq hn
  refine ⟨hlow, ?_⟩
  simp only [lowPhase, hquot, hmod, qx]

end BoundedHindman
