import Bounded_Hindman.TernaryPower
import Bounded_Hindman.ArithmeticClosure

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def pow3LeFormula : L2Formula 2 1 :=
  .bdExLe (.var 0) (mPairMemFormula 0 (.var 1) (.var 2))

theorem isSigma0_pow3LeFormula : pow3LeFormula.IsSigma0 :=
  .bdExLe _ (isSigma0_mPairMemFormula _ _ _)

theorem holds_pow3LeFormula_iff (hI0 : ModelsISigma 0 M S)
    (p : TernaryPowerData M) (x a : M) :
    pow3LeFormula.Holds (Fin.snoc ![x] a) ![codedGraph p.pow3] ↔ p.pow3 a ≤ x := by
  simp only [pow3LeFormula, L2Formula.holds_bdExLe,
    holds_mPairMemFormula_iff hI0, L2Term.eval_var]
  change (∃ q ≤ x, mPair a q ∈ codedGraph p.pow3) ↔ p.pow3 a ≤ x
  simp only [pair_mem_codedGraph_iff hI0]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ hq,
    fun h ↦ ⟨p.pow3 a, h, rfl⟩⟩

theorem exists_high_bounds (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    ∃ a : M, p.pow3 a ≤ x ∧ x < p.pow3 (a + 1) := by
  have hgraph : codedGraph p.pow3 ∈ S := hp
  have hpar : ∀ j : Fin 1, (![codedGraph p.pow3] : Fin 1 → Set M) j ∈ S := by
    intro j
    fin_cases j
    exact hgraph
  have h1x : (1 : M) ≤ x := by
    simpa only [zero_add] using (add_one_le_iff.mpr hx)
  obtain ⟨a, _, ha, hmax⟩ := exists_greatest_sigma0 hRCA.1.1
    pow3LeFormula isSigma0_pow3LeFormula ![x] ![codedGraph p.pow3] hpar (x + 1)
    ⟨0, lt_of_le_of_lt zero_le (ExpArith.lt_add_one x),
      (holds_pow3LeFormula_iff hRCA.1.1 p x 0).mpr (p.pow3_zero ▸ h1x)⟩
  have hax : p.pow3 a ≤ x := (holds_pow3LeFormula_iff hRCA.1.1 p x a).mp ha
  refine ⟨a, hax, ?_⟩
  by_contra hn
  have hnext : p.pow3 (a + 1) ≤ x := not_lt.mp hn
  have habound : a + 1 < x + 1 :=
    lt_trans (lt_of_lt_of_le (p.lt_pow3 (a + 1)) hnext) (ExpArith.lt_add_one x)
  exact hmax (a + 1) habound (ExpArith.lt_add_one a)
    ((holds_pow3LeFormula_iff hRCA.1.1 p x (a + 1)).mpr hnext)

noncomputable def high (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) (x : M) : M :=
  if hx : 0 < x then Classical.choose (exists_high_bounds p hRCA hp hx) else 0

@[simp] theorem high_zero (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) :
    high p hRCA hp 0 = 0 := by
  simp only [high, lt_self_iff_false, dite_false]

theorem high_bounds (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    p.pow3 (high p hRCA hp x) ≤ x ∧
      x < p.pow3 (high p hRCA hp x + 1) := by
  simpa only [high, dite_eq_left hx] using
    (Classical.choose_spec (exists_high_bounds p hRCA hp hx))

theorem high_bounds_mul (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    p.pow3 (high p hRCA hp x) ≤ x ∧
      x < 3 * p.pow3 (high p hRCA hp x) := by
  simpa only [p.pow3_succ] using high_bounds p hRCA hp hx

theorem high_le (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) (x : M) :
    high p hRCA hp x ≤ x := by
  by_cases hx : 0 < x
  · exact le_of_lt (lt_of_lt_of_le (p.lt_pow3 _) (high_bounds p hRCA hp hx).1)
  · simp only [high, dite_eq_right hx]
    exact zero_le

theorem high_eq_of_bounds (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3)
    {x a : M} (hl : p.pow3 a ≤ x) (hu : x < p.pow3 (a + 1)) :
    high p hRCA hp x = a := by
  have hx : 0 < x := lt_of_lt_of_le (p.pow3_pos a) hl
  obtain ⟨hl', hu'⟩ := high_bounds p hRCA hp hx
  rcases lt_trichotomy (high p hRCA hp x) a with hlt | heq | hgt
  · have hpow := p.pow3_strictMono.monotone (add_one_le_iff.mpr hlt)
    exact False.elim (not_le_of_gt hu' (hpow.trans hl))
  · exact heq
  · have hpow := p.pow3_strictMono.monotone (add_one_le_iff.mpr hgt)
    exact False.elim (not_le_of_gt hu (hpow.trans hl'))

def highGraphFormula : L2Formula 2 1 :=
  .or (.and (.eq (.var 0) .zero) (.eq (.var 1) .zero))
    (.and (.lt .zero (.var 0))
      (.bdExLe (.var 0)
        (.and (mPairMemFormula 0 (.var 1) (.var 2))
          (.lt (.var 0) (.mul (.natLit 3) (.var 2))))))

theorem isSigma0_highGraphFormula : highGraphFormula.IsSigma0 :=
  .or (.and (.eq _ _) (.eq _ _))
    (.and (.lt _ _) (.bdExLe _ (.and (isSigma0_mPairMemFormula _ _ _) (.lt _ _))))

theorem holds_highGraphFormula_iff (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) (x a : M) :
    highGraphFormula.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) a)
      ![codedGraph p.pow3] ↔ high p hRCA hp x = a := by
  simp only [highGraphFormula, L2Formula.holds_or, L2Formula.holds_and,
    L2Formula.holds_eq, L2Formula.holds_lt, L2Formula.holds_bdExLe,
    holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var, L2Term.eval_zero,
    L2Term.eval_mul, L2Term.eval_natLit]
  change (x = 0 ∧ a = 0 ∨
    (0 < x ∧ ∃ q ≤ x, mPair a q ∈ codedGraph p.pow3 ∧ x < 3 * q)) ↔ _
  simp only [pair_mem_codedGraph_iff hRCA.1.1]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨_, q, hq, heq, hu⟩)
    · exact high_zero p hRCA hp
    · apply high_eq_of_bounds p hRCA hp (heq ▸ hq)
      simpa only [p.pow3_succ, heq] using hu
  · intro heq
    by_cases hx : x = 0
    · exact Or.inl ⟨hx, heq.symm.trans (hx ▸ high_zero p hRCA hp)⟩
    · have hxpos : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx)
      obtain ⟨hl, hu⟩ := high_bounds_mul p hRCA hp hxpos
      rw [heq] at hl hu
      exact Or.inr ⟨hxpos, p.pow3 a, hl, rfl, hu⟩

theorem isCodedFun_high (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) :
    IsCodedFun M S (high p hRCA hp) := by
  apply hRCA.1.isCodedFun_of_isSigma0 highGraphFormula isSigma0_highGraphFormula
    Fin.elim0 ![codedGraph p.pow3]
  · intro j
    fin_cases j
    exact hp
  · exact holds_highGraphFormula_iff p hRCA hp

theorem high_mono (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) :
    Monotone (high p hRCA hp) := by
  intro x y hxy
  by_cases hx : x = 0
  · simp only [hx, high_zero]
    exact zero_le
  · have hxpos : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx)
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    by_contra hn
    have hlt : high p hRCA hp y < high p hRCA hp x := lt_of_not_ge hn
    have hpow := p.pow3_strictMono.monotone (add_one_le_iff.mpr hlt)
    exact not_le_of_gt (high_bounds p hRCA hp hypos).2
      (hpow.trans ((high_bounds p hRCA hp hxpos).1.trans hxy))

theorem high_cofinal (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3) :
    ∀ b : M, ∃ B : M, ∀ x : M, B < x → b < high p hRCA hp x := by
  intro b
  refine ⟨p.pow3 (b + 1), fun x hx ↦ ?_⟩
  have hxpos : 0 < x := lt_trans (p.pow3_pos _) hx
  by_contra hn
  have hle : high p hRCA hp x ≤ b := not_lt.mp hn
  have hpow := p.pow3_strictMono.monotone (add_le_add hle (le_refl (1 : M)))
  exact not_lt_of_ge ((high_bounds p hRCA hp hxpos).2.le.trans hpow) hx

theorem high_add_cases (p : TernaryPowerData M)
    (hRCA : ModelsRCA0 M S) (hp : IsCodedFun M S p.pow3)
    {x y : M} (hx : 0 < x) (hy : 0 < y)
    (hhi : high p hRCA hp x < high p hRCA hp y) :
    high p hRCA hp (x + y) = high p hRCA hp y ∨
      high p hRCA hp (x + y) = high p hRCA hp y + 1 := by
  let m := high p hRCA hp y
  have hxlt : x < p.pow3 m :=
    lt_of_lt_of_le (high_bounds p hRCA hp hx).2
      (p.pow3_strictMono.monotone (add_one_le_iff.mpr hhi))
  have hylt : y < 3 * p.pow3 m := (high_bounds_mul p hRCA hp hy).2
  have hq3 : p.pow3 m ≤ 3 * p.pow3 m := by
    calc p.pow3 m ≤ p.pow3 m + p.pow3 m + p.pow3 m :=
        (le_self_add : p.pow3 m ≤ p.pow3 m + p.pow3 m).trans le_self_add
      _ = 3 * p.pow3 m := by ring
  have hsumlt : x + y < p.pow3 ((m + 1) + 1) := by
    calc x + y < p.pow3 m + 3 * p.pow3 m := add_lt_add hxlt hylt
      _ ≤ 3 * p.pow3 m + 3 * p.pow3 m := add_le_add hq3 (le_refl _)
      _ ≤ 3 * p.pow3 m + 3 * p.pow3 m + 3 * p.pow3 m := le_self_add
      _ = p.pow3 ((m + 1) + 1) := by rw [p.pow3_succ, p.pow3_succ]; ring
  have hsumpos : 0 < x + y := lt_of_lt_of_le hy (show y ≤ x + y from le_add_self)
  have hLower : m ≤ high p hRCA hp (x + y) :=
    high_mono p hRCA hp (show y ≤ x + y from le_add_self)
  have hUpper : high p hRCA hp (x + y) ≤ m + 1 := by
    by_contra hn
    have hnext : (m + 1) + 1 ≤ high p hRCA hp (x + y) :=
      add_one_le_iff.mpr (lt_of_not_ge hn)
    exact not_le_of_gt hsumlt
      ((p.pow3_strictMono.monotone hnext).trans (high_bounds p hRCA hp hsumpos).1)
  rcases lt_or_eq_of_le hLower with hlt | heq
  · exact Or.inr (le_antisymm hUpper (add_one_le_iff.mpr hlt))
  · exact Or.inl heq.symm

end BoundedHindman
