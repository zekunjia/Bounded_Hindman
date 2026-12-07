import Bounded_Hindman.SeparationRandomFiberEffective
import Bounded_Hindman.SeparationRandomFiberMeasure

open Filter MeasureTheory Set Topology Computability
open scoped BigOperators ENNReal

namespace BoundedHindman.Separation

set_option maxHeartbeats 1000000

noncomputable def trigSum (A : List ℕ) (h : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range A.length, f (2 * Real.pi * h * (A.getD k 0 : ℝ) * x)

noncomputable def trigEnergy (A : List ℕ) (h : ℤ) (x : ℝ) : ℝ :=
  trigSum A h Real.cos x ^ 2 + trigSum A h Real.sin x ^ 2

def energyLipschitz (A : List ℕ) (h : ℤ) : ℕ :=
  32 * A.length * h.natAbs * ∑ k ∈ Finset.range A.length, A.getD k 0

lemma abs_trigSum_le (A : List ℕ) (h : ℤ) (f : ℝ → ℝ)
    (hf : ∀x, |f x| ≤ 1) (x : ℝ) : |trigSum A h f x| ≤ A.length := by
  calc
    |trigSum A h f x| ≤ ∑ k ∈ Finset.range A.length,
        |f (2 * Real.pi * h * (A.getD k 0 : ℝ) * x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range A.length, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hf _
    _ = A.length := by simp

lemma abs_trigSum_sub_le (A : List ℕ) (h : ℤ) (f : ℝ → ℝ)
    (hf : ∀x y, |f x - f y| ≤ |x-y|) (x y : ℝ) :
    |trigSum A h f x - trigSum A h f y| ≤
      (8 * h.natAbs * (∑ k ∈ Finset.range A.length, A.getD k 0) : ℕ) * |x-y| := by
  have hphase (k : ℕ) :
      |2 * Real.pi * h * (A.getD k 0 : ℝ) * x -
        2 * Real.pi * h * (A.getD k 0 : ℝ) * y| ≤
      (8 : ℝ) * h.natAbs * A.getD k 0 * |x-y| := by
    have hhabs : |(h : ℝ)| = (h.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul]
    simp only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos,
      Nat.abs_cast, hhabs]
    gcongr
    linarith [Real.pi_le_four]
  calc
    |trigSum A h f x - trigSum A h f y| =
      |∑ k ∈ Finset.range A.length,
        (f (2 * Real.pi * h * (A.getD k 0 : ℝ) * x) -
          f (2 * Real.pi * h * (A.getD k 0 : ℝ) * y))| := by
        rw [trigSum, trigSum, Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range A.length,
        |f (2 * Real.pi * h * (A.getD k 0 : ℝ) * x) -
          f (2 * Real.pi * h * (A.getD k 0 : ℝ) * y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range A.length,
        (8 : ℝ) * h.natAbs * A.getD k 0 * |x-y| :=
      Finset.sum_le_sum fun k _ ↦ (hf _ _).trans (hphase k)
    _ = _ := by
      push_cast
      rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma abs_sq_sub_sq_le {u v B D : ℝ}
    (hu : |u| ≤ B) (hv : |v| ≤ B) (hd : |u-v| ≤ D) (hD : 0 ≤ D) :
    |u^2-v^2| ≤ 2 * B * D := by
  have hB : 0 ≤ B := (abs_nonneg u).trans hu
  rw [sq_sub_sq, abs_mul]
  have hs : |u+v| ≤ 2 * B := (abs_add_le u v).trans (by linarith)
  nlinarith [mul_le_mul hd hs (abs_nonneg (u+v)) hD]

theorem trigEnergy_lipschitz (A : List ℕ) (h : ℤ) (x y : ℝ) :
    |trigEnergy A h x - trigEnergy A h y| ≤ energyLipschitz A h * |x-y| := by
  have hc := abs_sq_sub_sq_le
    (abs_trigSum_le A h Real.cos Real.abs_cos_le_one x)
    (abs_trigSum_le A h Real.cos Real.abs_cos_le_one y)
    (abs_trigSum_sub_le A h Real.cos Real.abs_cos_sub_cos_le x y) (by positivity)
  have hs := abs_sq_sub_sq_le
    (abs_trigSum_le A h Real.sin Real.abs_sin_le_one x)
    (abs_trigSum_le A h Real.sin Real.abs_sin_le_one y)
    (abs_trigSum_sub_le A h Real.sin Real.abs_sin_sub_sin_le x y) (by positivity)
  have hsplit : trigEnergy A h x - trigEnergy A h y =
      (trigSum A h Real.cos x ^ 2 - trigSum A h Real.cos y ^ 2) +
      (trigSum A h Real.sin x ^ 2 - trigSum A h Real.sin y ^ 2) := by
    unfold trigEnergy
    ring
  rw [hsplit]
  have hadd := abs_add_le (trigSum A h Real.cos x ^ 2 - trigSum A h Real.cos y ^ 2)
    (trigSum A h Real.sin x ^ 2 - trigSum A h Real.sin y ^ 2)
  unfold energyLipschitz
  push_cast at hc hs ⊢
  nlinarith

open PaperLib.ComputableAnalysis

private lemma list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem computable_energyLipschitz (h : ℤ) : Computable (fun A ↦ energyLipschitz A h) := by
  have hm : Primrec (fun A : List ℕ ↦
      ((List.range A.length).map (fun k ↦ A.getD k 0)).sum) :=
    Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.list_getD 0))
  have hs : Computable (fun A : List ℕ ↦ ∑ k ∈ Finset.range A.length, A.getD k 0) :=
    hm.to_comp.of_eq fun A ↦ list_sum_map_range _ _
  exact Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 32) Primrec.list_length.to_comp)
      (Computable.const h.natAbs)) hs

private lemma ratMap_of_computable {α : Type*} [Primcodable α] {q : α → ℚ}
    (hq : Computable q) : IsComputableRatMap q :=
  isComputableRatMap_iff_num_den.mpr
    ⟨Computability.computable_rat_num.comp hq, Computability.computable_rat_den.comp hq⟩

theorem computableRealSeq_trigEnergy (A : ℕ → List ℕ) (hA : Computable A)
    (h : ℤ) (q : ℕ → ℚ) (hq : Computable q) :
    IsComputableRealSeq (fun n ↦ trigEnergy (A n) h (q n : ℝ)) := by
  have hg : Computable₂ (fun n k ↦ (A n).getD k 0) :=
    (Primrec.list_getD 0).to_comp.comp (hA.comp Computable.fst) Computable.snd
  have hgR := isComputableRealDoubleSeq_nat hg
  have hqR : IsComputableRealDoubleSeq (fun n (_ : ℕ) ↦ (q n : ℝ)) :=
    isComputableRealDoubleSeq_rat ((ratMap_of_computable hq).comp Computable.fst).to₂
  have hc : IsComputableRealDoubleSeq (fun (_n _k : ℕ) ↦ 2 * Real.pi * (h : ℝ)) :=
    (isComputableReal_two_pi.mul (isComputableReal_int h)).constSeq
  have hp := (hc.mul hgR).mul hqR
  have hl : Computable (fun n ↦ (A n).length) := Primrec.list_length.to_comp.comp hA
  exact ((hp.cos.sum_range hl).pow (Computable.const 2)).add
    ((hp.sin.sum_range hl).pow (Computable.const 2))

def EnergyCertificate (h : ℤ) (A : List ℕ) (t : ℚ) (p : ℚ × ℚ) : Prop :=
  (t : ℝ) + energyLipschitz A h * ((p.2 : ℝ) - p.1) < trigEnergy A h (p.1 : ℝ)

private def effectiveDecode {α : Type*} [Primcodable α] (a : α) (n : ℕ) : α :=
  (Encodable.decode n).getD a

private lemma computable_decode_default {α : Type*} [Primcodable α] (a : α) :
    Computable (effectiveDecode a) :=
  Primrec.option_getD.to_comp.comp Computable.decode (Computable.const a)

theorem re_energyCertificate (h : ℤ) :
    REPred (fun p : List ℕ × ℚ × ℚ × ℚ ↦
      EnergyCertificate h p.1 p.2.1 (p.2.2.1, p.2.2.2)) := by
  let decode : ℕ → List ℕ × ℚ × ℚ × ℚ := effectiveDecode ([], 0, 0, 0)
  have hd : Computable decode :=
    computable_decode_default (α := List ℕ × ℚ × ℚ × ℚ) ([], 0, 0, 0)
  have hA := Computable.fst.comp hd
  have ht := Computable.fst.comp (Computable.snd.comp hd)
  have hlo := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hd))
  have hhi := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hd))
  have hth : Computable (fun n ↦ (decode n).2.1 +
      (energyLipschitz (decode n).1 h : ℚ) * ((decode n).2.2.2 - (decode n).2.2.1)) :=
    Computability.computable_rat_add.comp ht
      (Computability.computable_rat_mul.comp
        (Computability.computable_rat_ofNat.comp ((computable_energyLipschitz h).comp hA))
        (Computability.computable_rat_sub.comp hhi hlo))
  have hc := (computableRealSeq_trigEnergy (fun n ↦ (decode n).1) hA h
      (fun n ↦ (decode n).2.2.1) hlo).sub
    (isComputableRealSeq_rat (ratMap_of_computable hth))
  have hre := Effective.re_comp (Effective.re_pos hc)
    (Computable.encode (α := List ℕ × ℚ × ℚ × ℚ))
  refine hre.of_eq fun p ↦ ?_
  simp only [decode, effectiveDecode, Encodable.encodek, Option.getD_some]
  simp only [EnergyCertificate]
  push_cast
  exact sub_pos

theorem EnergyCertificate.sound {h : ℤ} {A : List ℕ} {t : ℚ} {p : ℚ × ℚ}
    (hc : EnergyCertificate h A t p) {x : ℝ} (hx : x ∈ Ioo (p.1 : ℝ) p.2) :
    (t : ℝ) < trigEnergy A h x := by
  have hl := trigEnergy_lipschitz A h (p.1 : ℝ) x
  rw [abs_sub_comm (p.1 : ℝ) x, abs_of_pos (sub_pos.mpr hx.1)] at hl
  have hle := (le_abs_self (trigEnergy A h p.1 - trigEnergy A h x)).trans hl
  dsimp only [EnergyCertificate] at hc
  have hn : (0 : ℝ) ≤ energyLipschitz A h := by positivity
  have hp := hx.2
  nlinarith

theorem exists_energyCertificate {h : ℤ} {A : List ℕ} {t : ℚ} {x : ℝ}
    (hx : (t : ℝ) < trigEnergy A h x) :
    ∃p : ℚ × ℚ, x ∈ Ioo (p.1 : ℝ) p.2 ∧ EnergyCertificate h A t p := by
  let L : ℝ := energyLipschitz A h
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let δ : ℝ := (trigEnergy A h x - t) / (4 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : 4 * (L + 1) * δ = trigEnergy A h x - t := by
    dsimp [δ]
    field_simp
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x+δ by linarith)
  refine ⟨(a, b), ⟨ha2, hb1⟩, ?_⟩
  have hl := trigEnergy_lipschitz A h x (a : ℝ)
  rw [abs_of_pos (sub_pos.mpr ha2)] at hl
  have hlow := (le_abs_self (trigEnergy A h x - trigEnergy A h a)).trans hl
  change (t : ℝ) + L * ((b : ℝ) - a) < trigEnergy A h a
  change trigEnergy A h x - trigEnergy A h a ≤ L * (x - a) at hlow
  nlinarith

end BoundedHindman.Separation
