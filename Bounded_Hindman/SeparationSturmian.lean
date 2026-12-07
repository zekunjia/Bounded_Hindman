module

public import Bounded_Hindman.SeparationSturmianComputable
public import Bounded_Hindman.SeparationSturmianCompact

@[expose] public section

namespace BoundedHindman.Separation

open Computability Set Filter Topology

set_option maxHeartbeats 1000000

theorem ratColor_add_den_mul (β : ℚ) (a n : ℕ) :
    ratColor β (n + a * β.den) = ratColor β n := by
  have hd : (β.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β.den_ne_zero
  have hmul : (β.den : ℚ) * β = (β.num : ℚ) := by
    rw [mul_comm]
    exact (eq_div_iff hd).mp β.num_div_den.symm
  have heq : ((n + a * β.den : ℕ) : ℚ) * β =
      (n : ℚ) * β + (((a : ℤ) * β.num : ℤ) : ℚ) := by
    push_cast
    rw [add_mul, mul_assoc, hmul]
  simp only [ratColor, heq, Int.fract_add_intCast]

theorem realColor_zero {β : ℝ} (hβ : β < 1) : realColor β 0 = false := by
  have hh : ¬1 - β ≤ (0 : ℝ) := by linarith
  simp [realColor, hh]

theorem ratColor_eventually_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hI : Irrational α) {r : ℕ → ℚ}
    (hlim : Tendsto (fun s ↦ (r s : ℝ)) atTop (𝓝 α)) (n : ℕ) :
    ∀ᶠ s in atTop, ratColor (r s) n = realColor α ((n : ℝ) * α) := by
  by_cases hn : n = 0
  · subst n
    filter_upwards [hlim.eventually_lt_const hα.2] with s hs
    rw [ratColor_eq_realColor]
    simp only [Nat.cast_zero, zero_mul, realColor_zero hs, realColor_zero hα.2]
  have hNI := hI.natCast_mul hn
  have hfrac : Tendsto (fun s ↦ Int.fract ((n : ℝ) * (r s : ℝ))) atTop
      (𝓝 (Int.fract ((n : ℝ) * α))) :=
    (continuousAt_fract (hNI.ne_int _)).tendsto.comp (tendsto_const_nhds.mul hlim)
  have hne : Int.fract ((n : ℝ) * α) ≠ 1 - α := by
    intro he
    have hbad := (hI.natCast_mul (Nat.succ_ne_zero n)).ne_int (⌊(n : ℝ) * α⌋ + 1)
    apply hbad
    simp only [Int.fract] at he
    push_cast
    linarith
  rcases lt_or_gt_of_ne hne with hlo | hhi
  · filter_upwards [hfrac.eventually_lt (tendsto_const_nhds.sub hlim) hlo] with s hs
    rw [ratColor_eq_realColor]
    simp only [realColor, not_le.mpr hlo, not_le.mpr hs, decide_false]
  · filter_upwards [(tendsto_const_nhds.sub hlim).eventually_lt hfrac hhi] with s hs
    rw [ratColor_eq_realColor]
    simp only [realColor, hhi.le, hs.le, decide_true]

theorem rotationColor_window {r : ℕ → ℚ} {s n m : ℕ}
    (hlo : rotationCut r s ≤ n) (hhi : n < rotationCut r (s + 1))
    (hm : m ≤ s + 1)
    (hmatch : ∀ i < m, ratColor (r (s + 1)) i = ratColor (r s) i) :
    ∀ i < m, rotationColor r (n + i) = ratColor (r s) (n - rotationCut r s + i) := by
  intro i hi
  by_cases hinside : n + i < rotationCut r (s + 1)
  · rw [rotationColor_eq_on_block r (by omega) hinside]
    congr 1
    omega
  · have hnextlo : rotationCut r (s + 1) ≤ n + i := le_of_not_gt hinside
    have hlen : s + 2 ≤ rotationBlockLength r (s + 1) := le_rotationBlockLength r (s + 1)
    have hnexthi : n + i < rotationCut r (s + 1 + 1) := by
      rw [rotationCut_succ]
      omega
    rw [rotationColor_eq_on_block r hnextlo hnexthi]
    have hidx : n + i - rotationCut r (s + 1) < m := by omega
    rw [hmatch _ hidx]
    have hsplit : n - rotationCut r s + i =
        (n + i - rotationCut r (s + 1)) + (s + 1) * (r s).den := by
      have hcut := rotationCut_succ r s
      change rotationCut r (s + 1) = rotationCut r s + (s + 1) * (r s).den at hcut
      omega
    rw [hsplit, ratColor_add_den_mul]

theorem rotationColor_hasRotationTailApprox {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hI : Irrational α) {r : ℕ → ℚ}
    (hlim : Tendsto (fun s ↦ (r s : ℝ)) atTop (𝓝 α)) :
    HasRotationTailApprox α (rotationColor r) := by
  intro m ε hε
  have hpre : ∀ᶠ s in atTop, ∀ i ∈ Finset.range m,
      ratColor (r s) i = realColor α ((i : ℝ) * α) :=
    (eventually_all_finset (Finset.range m)).mpr fun i _ ↦
      ratColor_eventually_eq hα hI hlim i
  obtain ⟨P, hP⟩ := eventually_atTop.mp hpre
  have happ : ∀ᶠ s in atTop, |(r s : ℝ) - α| < ε := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hlim.eventually (Metric.ball_mem_nhds α hε)
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp happ
  let S := max m (max P Q)
  refine ⟨rotationCut r S, ?_⟩
  intro n hn
  let s := rotationStage r n
  have hSs : S ≤ s := le_rotationStage_of_cut_le r hn
  have hms : m ≤ s := (le_max_left _ _).trans hSs
  have hPs : P ≤ s := (le_trans (le_max_left P Q) (le_max_right m _)).trans hSs
  have hQs : Q ≤ s := (le_trans (le_max_right P Q) (le_max_right m _)).trans hSs
  refine ⟨(r s : ℝ), ((n - rotationCut r s : ℕ) : ℝ) * (r s : ℝ), hQ s hQs, ?_⟩
  intro i hi
  have hmatch : ∀ j < m, ratColor (r (s + 1)) j = ratColor (r s) j := by
    intro j hj
    exact (hP (s + 1) (by omega) j (Finset.mem_range.mpr hj)).trans
      (hP s hPs j (Finset.mem_range.mpr hj)).symm
  rw [rotationColor_window (rotationCut_stage_le r n) (lt_rotationCut_stage_succ r n)
    (by omega) hmatch i hi, ratColor_eq_realColor]
  congr 1
  push_cast
  ring

theorem exists_computable_rotation_color {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hI : Irrational α)
    (r : ℕ → ℚ) (hr : Computable r)
    (hlim : Tendsto (fun s ↦ (r s : ℝ)) atTop (𝓝 α)) :
    ∃ c : ℕ → Bool, Computable c ∧ ∀ H : Set ℕ, exactTwoSolution c H →
      ∃ q : Bool, ∃ ρ : UnitCircle, ∀ n ∈ H,
        ρ + (((n : ℝ) * α : ℝ) : UnitCircle) ∈ closedColorArc α q := by
  refine ⟨rotationColor r, computable_rotationColor hr, ?_⟩
  intro H hH
  exact (rotationColor_hasRotationTailApprox hα hI hlim).confines_solution hH

end BoundedHindman.Separation
