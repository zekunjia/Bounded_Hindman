/-
The lemma `computable_ratFloor` is adapted from the private `computable_rat_floor`
in PaperLib/Computability/ComputableAnalysis/SolovayReducibility.lean in
google-deepmind/formal-papers, revision
91adefe6461210c45db016e24d90cbff62062886, licensed under Apache-2.0.

Upstream notice for the adapted portion:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

The local adaptation renames and exports the lemma and uses `Encodable.encode`
and `Denumerable.ofNat_encode` in place of the upstream integer-encoding helpers.
See dependencies/ATTRIBUTION.md for attribution and
dependencies/licenses/Apache-2.0.txt for a copy of the upstream license.
-/

module

public import Bounded_Hindman.SeparationSturmianDefs
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import TauCeti.Computability.RE
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Find
public import Mathlib.Computability.Reduce

@[expose] public section

namespace BoundedHindman.Separation

set_option maxHeartbeats 1000000

open Computability Set Filter Topology

theorem computable_ratFloor : Computable (Int.floor : ℚ → ℤ) := by
  have hz : Computable fun p : ℚ × ℕ ↦ (Denumerable.ofNat ℤ p.2 : ℚ) :=
    computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (Denumerable.ofNat ℤ p.2 : ℚ) ≤ p.1 ∧ p.1 < (Denumerable.ofNat ℤ p.2 : ℚ) + 1 :=
    (ComputablePred.computable_of_manyOneReducible
        ⟨_, hz.pair Computable.fst, fun _ ↦ Iff.rfl⟩ computablePred_rat_le).and
      (ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.fst.pair (computable_rat_add.comp hz (Computable.const 1)),
          fun _ ↦ Iff.rfl⟩ computablePred_rat_lt)
  have hex : ∀ q : ℚ, ∃ k : ℕ,
      (Denumerable.ofNat ℤ k : ℚ) ≤ q ∧ q < (Denumerable.ofNat ℤ k : ℚ) + 1 := by
    intro q
    refine ⟨Encodable.encode ⌊q⌋, ?_⟩
    rw [Denumerable.ofNat_encode]
    exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩
  exact ((Primrec.ofNat ℤ).to_comp.comp (Computable.find hpred hex)).of_eq fun q ↦
    (Int.floor_eq_iff.mpr (Nat.find_spec (hex q))).symm

theorem computable_ratFract : Computable (Int.fract : ℚ → ℚ) :=
  computable_rat_sub.comp Computable.id (computable_rat_ofInt.comp computable_ratFloor)

def ratColor (β : ℚ) (n : ℕ) : Bool :=
  decide (1 - β ≤ Int.fract ((n : ℚ) * β))

theorem computable_ratColor : Computable₂ ratColor := by
  have hleft : Computable fun p : ℚ × ℕ ↦ 1 - p.1 :=
    computable_rat_sub.comp (Computable.const 1) Computable.fst
  have hright : Computable fun p : ℚ × ℕ ↦ Int.fract ((p.2 : ℚ) * p.1) :=
    computable_ratFract.comp
      (computable_rat_mul.comp (computable_rat_ofNat.comp Computable.snd) Computable.fst)
  have hdec : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) :=
    computablePred_rat_le.decide
  exact (hdec.comp (hleft.pair hright)).of_eq fun p ↦ rfl

theorem ratColor_eq_realColor (β : ℚ) (n : ℕ) :
    ratColor β n = realColor β ((n : ℝ) * β) := by
  unfold ratColor realColor
  congr 1
  exact propext (by
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_fract, Rat.cast_mul, Rat.cast_natCast]
      using (Rat.cast_le (K := ℝ) (p := 1 - β) (q := Int.fract ((n : ℚ) * β))).symm)

def rotationBlockLength (r : ℕ → ℚ) (s : ℕ) : ℕ := (s + 1) * (r s).den

def rotationCut (r : ℕ → ℚ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => rotationCut r s + rotationBlockLength r s

@[simp] theorem rotationCut_zero (r : ℕ → ℚ) : rotationCut r 0 = 0 := rfl
@[simp] theorem rotationCut_succ (r : ℕ → ℚ) (s : ℕ) :
    rotationCut r (s + 1) = rotationCut r s + rotationBlockLength r s := rfl

theorem le_rotationBlockLength (r : ℕ → ℚ) (s : ℕ) :
    s + 1 ≤ rotationBlockLength r s := by
  have hp := (r s).den_pos
  exact Nat.le_mul_of_pos_right _ hp

theorem rotationBlockLength_pos (r : ℕ → ℚ) (s : ℕ) :
    0 < rotationBlockLength r s := lt_of_lt_of_le (Nat.succ_pos s) (le_rotationBlockLength r s)

theorem rotationCut_strictMono (r : ℕ → ℚ) : StrictMono (rotationCut r) := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [rotationCut_succ]
  exact Nat.lt_add_of_pos_right (rotationBlockLength_pos r s)

theorem le_rotationCut (r : ℕ → ℚ) (s : ℕ) : s ≤ rotationCut r s :=
  (rotationCut_strictMono r).id_le s

theorem exists_rotationCut_gt (r : ℕ → ℚ) (n : ℕ) :
    ∃ s : ℕ, n < rotationCut r (s + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_rotationCut r (n + 1))⟩

def rotationStage (r : ℕ → ℚ) (n : ℕ) : ℕ := Nat.find (exists_rotationCut_gt r n)

theorem lt_rotationCut_stage_succ (r : ℕ → ℚ) (n : ℕ) :
    n < rotationCut r (rotationStage r n + 1) := Nat.find_spec (exists_rotationCut_gt r n)

theorem rotationCut_stage_le (r : ℕ → ℚ) (n : ℕ) :
    rotationCut r (rotationStage r n) ≤ n := by
  cases hs : rotationStage r n with
  | zero => simp
  | succ s =>
    have hmin := Nat.find_min (exists_rotationCut_gt r n) (m := s)
    have hlt : s < Nat.find (exists_rotationCut_gt r n) := by
      change s < rotationStage r n
      rw [hs]
      exact Nat.lt_succ_self s
    exact le_of_not_gt (hmin hlt)

theorem rotationStage_eq_of_bounds (r : ℕ → ℚ) {s n : ℕ}
    (hlo : rotationCut r s ≤ n) (hhi : n < rotationCut r (s + 1)) :
    rotationStage r n = s := by
  apply (Nat.find_eq_iff (exists_rotationCut_gt r n)).mpr
  refine ⟨hhi, ?_⟩
  intro k hk hkn
  have hcuts := (rotationCut_strictMono r).monotone (Nat.succ_le_of_lt hk)
  change rotationCut r (k + 1) ≤ rotationCut r s at hcuts
  omega

theorem le_rotationStage_of_cut_le (r : ℕ → ℚ) {s n : ℕ}
    (h : rotationCut r s ≤ n) : s ≤ rotationStage r n := by
  by_contra hn
  have hcut := (rotationCut_strictMono r).monotone
    (Nat.succ_le_of_lt (lt_of_not_ge hn))
  change rotationCut r (rotationStage r n + 1) ≤ rotationCut r s at hcut
  have hnext := lt_rotationCut_stage_succ r n
  omega

def rotationColor (r : ℕ → ℚ) (n : ℕ) : Bool :=
  ratColor (r (rotationStage r n)) (n - rotationCut r (rotationStage r n))

theorem rotationColor_eq_on_block (r : ℕ → ℚ) {s n : ℕ}
    (hlo : rotationCut r s ≤ n) (hhi : n < rotationCut r (s + 1)) :
    rotationColor r n = ratColor (r s) (n - rotationCut r s) := by
  unfold rotationColor
  rw [rotationStage_eq_of_bounds r hlo hhi]

theorem computable_rotationBlockLength {r : ℕ → ℚ} (hr : Computable r) :
    Computable (rotationBlockLength r) :=
  Primrec.nat_mul.to_comp.comp Primrec.succ.to_comp (computable_rat_den.comp hr)

theorem computable_rotationCut {r : ℕ → ℚ} (hr : Computable r) :
    Computable (rotationCut r) := by
  have h := Computable.nat_rec (Computable.id : Computable (fun n : ℕ ↦ n))
    (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((computable_rotationBlockLength hr).comp (Computable.fst.comp Computable.snd))).to₂
  have heq : ∀ n : ℕ,
      Nat.rec 0 (fun y IH ↦ IH + rotationBlockLength r y) n = rotationCut r n := by
    intro n
    induction n <;> simp [rotationCut, *]
  exact h.of_eq fun n ↦ heq n

theorem computable_rotationStage {r : ℕ → ℚ} (hr : Computable r) :
    Computable (rotationStage r) := by
  apply Computable.find
  exact ComputablePred.computable_of_manyOneReducible
    ⟨fun p : ℕ × ℕ ↦ (p.1, rotationCut r (p.2 + 1)),
      Computable.fst.pair ((computable_rotationCut hr).comp
        (Primrec.succ.to_comp.comp Computable.snd)), fun _ ↦ Iff.rfl⟩
    Primrec.nat_lt.computablePred

theorem computable_rotationColor {r : ℕ → ℚ} (hr : Computable r) :
    Computable (rotationColor r) :=
  computable_ratColor.comp (hr.comp (computable_rotationStage hr))
    (Primrec.nat_sub.to_comp.comp Computable.id
      ((computable_rotationCut hr).comp (computable_rotationStage hr)))

end BoundedHindman.Separation
