import PaperLib.Computability.AlgorithmicRandomness.Relativized.VanLambalgen
import PaperLib.Computability.BushyTree.Dnc

namespace BoundedHindman.Separation

open Computability PaperLib.Computability MeasureTheory
open TauCeti.Oracle.Single
open scoped Computability ENNReal

def prefixSampler (Y : ℕ → Bool) (e : ℕ) : ℕ :=
  Encodable.encode (prefixWord Y (e + 2))

theorem computableIn_prefixSampler (Y : ℕ → Bool) :
    ComputableIn {seqOracle Y} (prefixSampler Y) := by
  have hp := computableIn_prefixWord (computableIn_self Y)
  exact Primrec.encode.to_comp.computableIn.comp
    (hp.comp (Primrec.nat_add.to_comp.computableIn.comp
      (ComputableIn.id.pair (ComputableIn.const 2))))

private theorem prefixSampler_bad_measure_le (A : Set ℕ) (e : ℕ) :
    fairCoinMeasure {Y | prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (e + 2) := by
  classical
  by_cases h : ∃ Y, prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e
  · obtain ⟨Y₀, hY₀⟩ := h
    calc
      fairCoinMeasure {Y | prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e}
          ≤ fairCoinMeasure (PiNat.wordCylinder (prefixWord Y₀ (e + 2))) := by
            apply measure_mono
            intro Y hY
            have heq : prefixSampler Y e = prefixSampler Y₀ e := Part.mem_unique hY hY₀
            have hp : prefixWord Y (e + 2) = prefixWord Y₀ (e + 2) :=
              Encodable.encode_injective heq
            rw [← hp]
            simp
      _ = (2 : ℝ≥0∞)⁻¹ ^ (e + 2) := by simp
  · have he : {Y | prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e} = ∅ := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hY ↦ h ⟨Y, hY⟩
    rw [he, measure_empty]
    exact zero_le

theorem prefixSampler_not_dnc_measure_le (A : Set ℕ) :
    fairCoinMeasure {Y | ¬ IsDNCRelativeTo A (prefixSampler Y)} ≤ (2 : ℝ≥0∞)⁻¹ := by
  classical
  have he : {Y | ¬ IsDNCRelativeTo A (prefixSampler Y)} =
      ⋃ e : ℕ, {Y | prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e} := by
    ext Y
    simp [IsDNCRelativeTo]
  rw [he]
  calc
    fairCoinMeasure (⋃ e : ℕ,
        {Y | prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e})
        ≤ ∑' e : ℕ, fairCoinMeasure
          {Y | prefixSampler Y e ∈ Code.eval A.oracle (Code.ofNatCode e) e} :=
      measure_iUnion_le _
    _ ≤ ∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (e + 2) :=
      tsum_le_tsum (prefixSampler_bad_measure_le A)
    _ = (2 : ℝ≥0∞)⁻¹ := by
      simp only [pow_add]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      have hs : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        apply ENNReal.sub_eq_of_eq_add (by norm_num)
        exact ENNReal.inv_two_add_inv_two.symm
      rw [hs, inv_inv]
      rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem exists_dnc_sampler_avoiding (A : Set ℕ) (E : Set (ℕ → Bool))
    (hE : fairCoinMeasure E = 0) :
    ∃ Y : ℕ → Bool, Y ∉ E ∧ IsDNCRelativeTo A (prefixSampler Y) := by
  classical
  by_contra h
  push Not at h
  have hcover : Set.univ ⊆ E ∪ {Y | ¬ IsDNCRelativeTo A (prefixSampler Y)} := by
    intro Y _
    by_cases hY : Y ∈ E
    · exact Or.inl hY
    · exact Or.inr (h Y hY)
  have hle := (measure_mono (μ := fairCoinMeasure) hcover).trans
    (measure_union_le _ _)
  rw [fairCoinMeasure_univ, hE, zero_add] at hle
  have := hle.trans (prefixSampler_not_dnc_measure_le A)
  norm_num at this

end BoundedHindman.Separation
