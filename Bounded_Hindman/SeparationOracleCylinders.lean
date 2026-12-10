/-
The finite-prefix representation and finite-use argument in this file are adapted
from PaperLib/Computability/AlgorithmicRandomness/Relativized/VanLambalgen.lean
in google-deepmind/formal-papers, revision
91adefe6461210c45db016e24d90cbff62062886, licensed under Apache-2.0.

The local adaptation proves and exports output-cylinder lemmas against TauCeti's
oracle evaluator. See dependencies/ATTRIBUTION.md for dependency attribution
and dependencies/licenses/Apache-2.0.txt for a copy of the upstream license.
-/

import Bounded_Hindman.SeparationRandomFiberEffective
import TauCeti.Computability.SingleOracle.Primrec

namespace BoundedHindman.Separation

open Set Computability Effective
open TauCeti.Oracle.Single

def prefixAnswers (σ : List Bool) (z : ℕ) : Option ℕ :=
  (σ[z]?).map fun b ↦ bif b then 1 else 0

theorem primrec₂_prefixAnswers : Primrec₂ prefixAnswers :=
  (Primrec.option_map Primrec.list_getElem?
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to₂).to₂

theorem prefixAnswers_eq_some_iff {σ : List Bool} {z y : ℕ} :
    prefixAnswers σ z = some y ↔
      ∃ h : z < σ.length, y = (bif σ[z] then 1 else 0) := by
  rw [prefixAnswers, Option.map_eq_some_iff]
  refine ⟨fun ⟨b, hb, hy⟩ ↦ ?_, fun ⟨hz, hy⟩ ↦
    ⟨σ[z], List.getElem?_eq_getElem hz, hy.symm⟩⟩
  obtain ⟨hz, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact ⟨hz, hy.symm⟩

def OutputWitness (e : Code) (n : ℕ) (σ : List Bool) (y : ℕ) : Prop :=
  ∃ s : ℕ, (Code.evaln (prefixAnswers σ) s e n).map Code.Halt.output = some y

theorem re_OutputWitness (e : Code) :
    REPred (fun p : ℕ × List Bool × ℕ ↦ OutputWitness e p.1 p.2.1 p.2.2) := by
  have heval : Primrec (fun p : (ℕ × List Bool × ℕ) × ℕ ↦
      Code.evaln (prefixAnswers p.1.2.1) p.2 e p.1.1) :=
    (Code.primrec_evaln primrec₂_prefixAnswers).comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.snd.pair ((Primrec.const e).pair (Primrec.fst.comp Primrec.fst))))
  have hout : Primrec (fun p : (ℕ × List Bool × ℕ) × ℕ ↦
      (Code.evaln (prefixAnswers p.1.2.1) p.2 e p.1.1).map Code.Halt.output) :=
    Primrec.option_map heval (Code.Halt.primrec_output.comp Primrec.snd).to₂
  have hpred : ComputablePred (fun p : (ℕ × List Bool × ℕ) × ℕ ↦
      (Code.evaln (prefixAnswers p.1.2.1) p.2 e p.1.1).map Code.Halt.output = some p.1.2.2) :=
    (Primrec.eq.comp hout (Primrec.option_some.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).computablePred
  exact ComputablePred.rePred_exists hpred

theorem OutputWitness.sound {e : Code} {n y : ℕ} {σ : List Bool}
    (h : OutputWitness e n σ y) {X : ℕ → Bool} (hX : X ∈ PiNat.wordCylinder σ) :
    y ∈ Code.eval ({z : ℕ | X z = true} : Set ℕ).oracle e n := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨d, hd, hy⟩ := Option.map_eq_some_iff.mp hs
  rw [← hy]
  apply Code.evaln_sound hd
  intro z _ w hw
  obtain ⟨hz, rfl⟩ := prefixAnswers_eq_some_iff.mp hw
  rw [Set.oracle_apply, Part.mem_some_iff]
  have heq := PiNat.mem_wordCylinder_iff.mp hX z hz
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, heq, Pi.one_apply]
  cases σ[z] <;> rfl

theorem evaln_prefixAnswers_of_setAnswers {X : ℕ → Bool} {L s : ℕ}
    {e : Code} {n : ℕ} {d : Code.Halt}
    (hd : Code.evaln (Code.setAnswers {z : ℕ | X z = true}) s e n = some d)
    (hL : d.use ≤ L) :
    Code.evaln (prefixAnswers (prefixWord X L)) s e n = some d := by
  apply Code.evaln_eq_some_of_eqOn hd
  intro z hz
  have hzL : z < L := (mem_Iio.mp hz).trans_le hL
  rw [Code.setAnswers_apply]
  symm
  apply prefixAnswers_eq_some_iff.mpr
  refine ⟨by simpa only [length_prefixWord] using hzL, ?_⟩
  rw [getElem_prefixWord]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  cases X z <;> rfl

theorem mem_eval_iff_outputWitness (e : Code) (X : ℕ → Bool) (n y : ℕ) :
    y ∈ Code.eval ({z : ℕ | X z = true} : Set ℕ).oracle e n ↔
      ∃ σ : List Bool, X ∈ PiNat.wordCylinder σ ∧ OutputWitness e n σ y := by
  constructor
  · intro h
    have hσ : ∀ z w,
        Code.setAnswers ({z : ℕ | X z = true} : Set ℕ) z = some w ↔
          w ∈ ({z : ℕ | X z = true} : Set ℕ).oracle z := by
      intro z w
      rw [Code.setAnswers_apply, Set.oracle_apply]
      simp only [Option.some.injEq, Part.mem_some_iff, eq_comm]
    obtain ⟨s, d, hd, hy⟩ := (Code.mem_eval_iff_exists_evaln hσ).mp h
    refine ⟨prefixWord X d.use, prefixWord_self_mem_wordCylinder _ _, s, ?_⟩
    rw [evaln_prefixAnswers_of_setAnswers hd le_rfl, Option.map_some, hy]
  · rintro ⟨σ, hX, h⟩
    exact h.sound hX

end BoundedHindman.Separation
