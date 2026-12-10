/-
The lemmas `re_exists` and `re_all_list` are adapted from private helpers in
PaperLib/Computability/AlgorithmicRandomness/RealRandomness.lean and
PaperLib/Computability/AlgorithmicRandomness/EffectiveSpace.lean, respectively,
in google-deepmind/formal-papers, revision
91adefe6461210c45db016e24d90cbff62062886, licensed under Apache-2.0.

Upstream notice for the portion adapted from RealRandomness.lean:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

The local adaptations rename and export the helpers with adjusted proof terms;
`re_all_list` uses `List.all` in place of the upstream fold.
See dependencies/ATTRIBUTION.md for the original lemma names and
dependencies/licenses/Apache-2.0.txt for a copy of the upstream license.
-/

import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
import PaperLib.Computability.ComputableAnalysis.Trigonometric
import TauCeti.Computability.SingleOracle.Evaln
import Bounded_Hindman.SeparationComputability

open Filter MeasureTheory Set Topology Computability
open scoped ENNReal

namespace BoundedHindman.Separation.Effective

variable {α β : Type*} [Primcodable α] [Primcodable β]

lemma re_comp {P : β → Prop} (hP : REPred P) {f : α → β} (hf : Computable f) :
    REPred (fun a ↦ P (f a)) := hP.comp hf

lemma cp_comp {P : β → Prop} (hP : ComputablePred P) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a ↦ P (f a)) := by
  classical
  exact (hP.decide.comp hf).computablePred

lemma re_and_cp {P Q : α → Prop} (hP : REPred P) (hQ : ComputablePred Q) :
    REPred (fun a ↦ P a ∧ Q a) := by
  classical
  refine (Partrec.cond hQ.decide hP Partrec.none).of_eq fun a ↦ Part.ext fun u ↦ ?_
  cases u
  by_cases h : Q a <;> simp [h, and_comm]

lemma re_exists {P : α × β → Prop} (hP : REPred P) :
    REPred (fun a ↦ ∃ b, P (a, b)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hP
  have hdom : ∀a b, P (a, b) ↔ (c.eval (Encodable.encode (a, b))).Dom := by
    intro a b
    have hh := congr_fun hc (Encodable.encode (a, b))
    simp only [Encodable.encodek] at hh
    rw [hh, Part.dom_iff_mem]
    simp
  let check : (α × ℕ) × β → Bool := fun p ↦
    (c.evaln p.1.2.unpair.1 (Encodable.encode (p.1.1, p.2))).isSome
  have hcpt : Computable check :=
    Primrec.option_isSome.to_comp.comp <|
      Nat.Partrec.Code.primrec_evaln.to_comp.comp <|
        (((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))).pair
          (Computable.const c)).pair
          (Computable.encode.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)))
  have hdecode : Computable (fun p : α × ℕ ↦ Encodable.decode (α := β) p.2.unpair.2) :=
    Primrec.decode.to_comp.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have htest : ComputablePred (fun p : (α × ℕ) × β ↦ check p = true) := by
    exact ((Primrec.eq.decide.to_comp).comp hcpt (Computable.const true)).computablePred
  refine (ComputablePred.rePred_exists
    (p := fun a n ↦ ∃b : β, Encodable.decode n.unpair.2 = some b ∧ check ((a, n), b) = true)
    (ComputablePred.exists_eq_some_and (q := fun p b ↦ check (p, b) = true)
      hdecode htest)).of_eq fun a ↦ ?_
  refine ⟨fun ⟨n, b, _, hb⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨b, (hdom a b).mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)⟩
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hdom a b).mp hb)
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact ⟨Nat.pair k (Encodable.encode b), b, by rw [Nat.unpair_pair, Encodable.encodek],
      by simp only [check, Nat.unpair_pair]; exact Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩

lemma re_all_list {P : α → Prop} (hP : REPred P) :
    REPred (fun L : List α ↦ ∀ a ∈ L, P a) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hP
  have hdom : ∀a, P a ↔ ∃s, (c.evaln s (Encodable.encode a)).isSome = true := by
    intro a
    have hh := congr_fun hc (Encodable.encode a)
    simp only [Encodable.encodek] at hh
    have hpd : P a ↔ (c.eval (Encodable.encode a)).Dom := by
      rw [hh, Part.dom_iff_mem]
      simp
    rw [hpd, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
    exact ⟨fun ⟨v, s, hs⟩ ↦ ⟨s, v, hs⟩, fun ⟨s, v, hs⟩ ↦ ⟨v, s, hs⟩⟩
  have hprim : Primrec (fun p : List α × ℕ ↦
      p.1.all fun a ↦ (c.evaln p.2 (Encodable.encode a)).isSome) :=
    Primrec.list_all Primrec.fst
      ((Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.snd.comp Primrec.fst).pair (Primrec.const c)).pair
          (Primrec.encode.comp Primrec.snd)).to₂)
  have hcp : ComputablePred (fun p : List α × ℕ ↦
      (p.1.all fun a ↦ (c.evaln p.2 (Encodable.encode a)).isSome) = true) :=
    ((Primrec.eq.decide.to_comp).comp hprim.to_comp (Computable.const true)).computablePred
  refine (ComputablePred.rePred_exists
    (p := fun L s ↦ (L.all fun a ↦ (c.evaln s (Encodable.encode a)).isSome) = true)
    hcp).of_eq fun L ↦ ?_
  simp only [List.all_eq_true]
  refine ⟨fun ⟨s, hs⟩ a ha ↦ (hdom a).mpr ⟨s, hs a ha⟩, fun h ↦ ?_⟩
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨s, hs⟩ := (hdom a).mp (h a List.mem_cons_self)
    obtain ⟨t, ht⟩ := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    refine ⟨max s t, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
      exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono (le_max_left s t) hy⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ht b hb)
      exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono (le_max_right s t) hy⟩

open PaperLib.ComputableAnalysis

theorem re_pos {x : ℕ → ℝ} (hx : IsComputableRealSeq x) :
    REPred (fun n ↦ 0 < x n) := by
  obtain ⟨q, hq, he⟩ := isComputableRealSeq_iff_exists_rat_approx.mp hx
  have hd : IsComputableRatMap (fun p : ℕ × ℕ ↦ (2 : ℚ)⁻¹ ^ p.2) :=
    (IsComputableRatMap.const ((2 : ℚ)⁻¹)).pow Computable.snd
  have hc : ComputablePred (fun p : ℕ × ℕ ↦ (2 : ℚ)⁻¹ ^ p.2 < q p.1 p.2) :=
    (hd.decide_lt hq).computablePred
  refine (ComputablePred.rePred_exists
    (p := fun n k ↦ (2 : ℚ)⁻¹ ^ k < q n k) hc).of_eq fun n ↦ ?_
  have he' (k : ℕ) : |x n - (q n k : ℝ)| < (2 : ℝ)⁻¹ ^ k := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using he n k
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (2 : ℝ)⁻¹ ^ k < (q n k : ℝ) := by
      have hh := Rat.cast_lt (K := ℝ).mpr hk
      push_cast at hh
      exact hh
    have hab := (abs_lt.mp (he' k)).1
    linarith
  · intro hn
    have ht : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (eventually_atTop.1 (ht.eventually (gt_mem_nhds (show 0 < x n / 2 by linarith))))
    have hk' := hk k le_rfl
    have hab := (abs_lt.mp (he' k)).2
    refine ⟨k, ?_⟩
    have hqr : (2 : ℝ)⁻¹ ^ k < (q n k : ℝ) := by linarith
    apply Rat.cast_lt (K := ℝ).mp
    push_cast
    exact hqr

end BoundedHindman.Separation.Effective
