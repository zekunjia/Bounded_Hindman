module

public import Bounded_Hindman.SeparationSturmianDefs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace BoundedHindman.Separation

open Set Filter Topology

theorem HasRotationTailApprox.confines_solution {α : ℝ} {c : ℕ → Bool}
    (hc : HasRotationTailApprox α c) {H : Set ℕ} (hH : exactTwoSolution c H) :
    ∃ q : Bool, ∃ ρ : UnitCircle, ∀ n ∈ H,
      ρ + (((n : ℝ) * α : ℝ) : UnitCircle) ∈ closedColorArc α q := by
  classical
  obtain ⟨hInf, _, q, hhom⟩ := hH
  have hex : ∀ k : ℕ, ∃ β ρ : ℝ,
      |β - α| < 1 / ((k : ℝ) + 1) ∧ ρ ∈ Icc (0 : ℝ) 1 ∧
      ∀ n ∈ H, n ≤ k → realColor β (ρ + (n : ℝ) * β) = q := by
    intro k
    have hpos : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := hc (k + 1) _ hpos
    obtain ⟨y, hy, hlarge⟩ := hInf.exists_gt (max N k)
    obtain ⟨β, ρ, hβ, hrot⟩ := hN y (le_trans (le_max_left _ _) hlarge.le)
    refine ⟨β, Int.fract ρ, hβ,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    intro n hn hnk
    rw [realColor_fract_add]
    have hnlt : n < k + 1 := Nat.lt_succ_of_le hnk
    rw [← hrot n hnlt]
    have hny : n < y := lt_of_le_of_lt (hnk.trans (le_max_right _ _)) hlarge
    simpa only [Nat.add_comm y n] using hhom n hn y hy hny
  choose β ρ hβ hρ hcol using hex
  have hβlim : Tendsto β atTop (𝓝 α) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using
      (squeeze_zero (fun k ↦ abs_nonneg (β k - α))
        (fun k ↦ (hβ k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨u, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hρ
  refine ⟨q, (u : UnitCircle), ?_⟩
  intro n hn
  have hβφ := hβlim.comp hφ.tendsto_atTop
  have ht : Tendsto (fun s ↦ ρ (φ s) + (n : ℝ) * β (φ s)) atTop
      (𝓝 (u + (n : ℝ) * α)) :=
    hlim.add (tendsto_const_nhds.mul hβφ)
  have hq : ∀ᶠ s in atTop,
      realColor (β (φ s)) (ρ (φ s) + (n : ℝ) * β (φ s)) = q := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with s hs
    exact hcol (φ s) n hn hs
  have hm := mem_closedColorArc_of_tendsto hβφ ht hq
  simpa only [AddCircle.coe_add] using hm

end BoundedHindman.Separation
