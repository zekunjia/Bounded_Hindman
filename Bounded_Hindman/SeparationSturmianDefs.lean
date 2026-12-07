module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Sequences
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace BoundedHindman.Separation

open Set Filter Topology

def exactTwoSolution (c : ℕ → Bool) (H : Set ℕ) : Prop :=
  H.Infinite ∧ (∀ x ∈ H, 0 < x) ∧
    ∃ q : Bool, ∀ x ∈ H, ∀ y ∈ H, x < y → c (x + y) = q

abbrev UnitCircle := AddCircle (1 : ℝ)

noncomputable def realColor (β t : ℝ) : Bool :=
  decide (1 - β ≤ Int.fract t)

def closedColorArc (α : ℝ) (q : Bool) : Set UnitCircle :=
  if q then ((↑) : ℝ → UnitCircle) '' Icc (1 - α) 1
  else ((↑) : ℝ → UnitCircle) '' Icc 0 (1 - α)

theorem isCompact_closedColorArc (α : ℝ) (q : Bool) :
    IsCompact (closedColorArc α q) := by
  cases q <;> exact isCompact_Icc.image (AddCircle.continuous_mk' 1)

theorem isClosed_closedColorArc (α : ℝ) (q : Bool) :
    IsClosed (closedColorArc α q) :=
  (isCompact_closedColorArc α q).isClosed

theorem realColor_add_int (β t : ℝ) (z : ℤ) :
    realColor β (t + z) = realColor β t := by
  simp only [realColor, Int.fract_add_intCast]

theorem realColor_fract_add (β t u : ℝ) :
    realColor β (Int.fract t + u) = realColor β (t + u) := by
  have heq : Int.fract t + u = t + u + (-⌊t⌋ : ℤ) := by
    simp only [Int.fract, Int.cast_neg]
    ring
  rw [heq, realColor_add_int]

theorem mem_closedColorArc (β t : ℝ) :
    (t : UnitCircle) ∈ closedColorArc β (realColor β t) := by
  have hrepr : ((Int.fract t : ℝ) : UnitCircle) = (t : UnitCircle) :=
    AddCircle.coe_fract t
  by_cases h : 1 - β ≤ Int.fract t
  · simp only [realColor, h, decide_true, closedColorArc, ↓reduceIte]
    exact ⟨Int.fract t, ⟨h, (Int.fract_lt_one t).le⟩, hrepr⟩
  · simp only [realColor, h, decide_false, closedColorArc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (lt_of_not_ge h).le⟩, hrepr⟩

private theorem coe_ne_of_gap {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hy : y ∈ Icc a b)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hgap : x < a ∨ b < x) :
    (y : UnitCircle) ≠ (x : UnitCircle) := by
  intro heq
  by_cases hy1 : y = 1
  · subst y
    have hx0 : (x : UnitCircle) = 0 := by simpa only [AddCircle.coe_period] using heq.symm
    have hxr : x = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := (1 : ℝ)) ⟨hx.1.le, hx.2⟩).mp hx0
    linarith [hx.1]
  · have hyI : y ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨ha.trans hy.1, by simpa only [zero_add] using lt_of_le_of_ne (hy.2.trans hb) hy1⟩
    have hxI : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx.1.le, by simpa only [zero_add] using hx.2⟩
    have hyx : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hyI hxI).mp heq
    subst y
    rcases hgap with h | h <;> linarith [hy.1, hy.2]

theorem closedColorArc_ne_univ {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (q : Bool) :
    closedColorArc α q ≠ univ := by
  cases q with
  | false =>
    intro heq
    have hx : ((1 - α / 2 : ℝ) : UnitCircle) ∈ closedColorArc α false := by rw [heq]; trivial
    obtain ⟨y, hy, he⟩ := hx
    exact coe_ne_of_gap (by norm_num : (0 : ℝ) ≤ 0) (by linarith [hα.1] : 1 - α ≤ 1)
      hy ⟨by linarith [hα.2], by linarith [hα.1]⟩ (Or.inr (by linarith [hα.1])) he
  | true =>
    intro heq
    have hx : (((1 - α) / 2 : ℝ) : UnitCircle) ∈ closedColorArc α true := by rw [heq]; trivial
    obtain ⟨y, hy, he⟩ := hx
    exact coe_ne_of_gap (by linarith [hα.2] : 0 ≤ 1 - α) le_rfl hy
      ⟨by linarith [hα.2], by linarith [hα.1]⟩ (Or.inl (by linarith [hα.2])) he

theorem mem_closedColorArc_of_tendsto {β t : ℕ → ℝ} {α u : ℝ} {q : Bool}
    (hβ : Tendsto β atTop (𝓝 α)) (ht : Tendsto t atTop (𝓝 u))
    (hq : ∀ᶠ s in atTop, realColor (β s) (t s) = q) :
    (u : UnitCircle) ∈ closedColorArc α q := by
  obtain ⟨v, hv, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (fun s : ℕ ↦ (show Int.fract (t s) ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
  have hβφ := hβ.comp hφ.tendsto_atTop
  have htφ := ht.comp hφ.tendsto_atTop
  have hqφ := hφ.tendsto_atTop.eventually hq
  have hcoe : (v : UnitCircle) = (u : UnitCircle) := by
    apply tendsto_nhds_unique ((AddCircle.continuous_mk' 1).tendsto v |>.comp hlim)
    change Tendsto (fun s ↦ ((Int.fract (t (φ s)) : ℝ) : UnitCircle)) atTop (𝓝 (u : UnitCircle))
    simp only [AddCircle.coe_fract]
    exact ((AddCircle.continuous_mk' 1).tendsto u |>.comp htφ)
  cases q with
  | false =>
    have hle : v ≤ 1 - α := by
      apply le_of_tendsto_of_tendsto hlim (tendsto_const_nhds.sub hβφ)
      filter_upwards [hqφ] with s hs
      have h : ¬1 - β (φ s) ≤ Int.fract (t (φ s)) := by
        simpa only [realColor, decide_eq_false_iff_not] using hs
      exact (lt_of_not_ge h).le
    exact ⟨v, ⟨hv.1, hle⟩, hcoe⟩
  | true =>
    have hle : 1 - α ≤ v := by
      apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hβφ) hlim
      filter_upwards [hqφ] with s hs
      change 1 - β (φ s) ≤ Int.fract (t (φ s))
      exact of_decide_eq_true hs
    exact ⟨v, ⟨hle, hv.2⟩, hcoe⟩

def HasRotationTailApprox (α : ℝ) (c : ℕ → Bool) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ β ρ : ℝ, |β - α| < ε ∧
      ∀ i : ℕ, i < m → c (n + i) = realColor β (ρ + (i : ℝ) * β)

end BoundedHindman.Separation
