import Bounded_Hindman.SeparationSampler

namespace BoundedHindman.Separation

open Computability PaperLib.Computability MeasureTheory
open scoped Computability ENNReal

abbrev Cantor := ℕ → Bool

def TuringUpward (Q : Set Cantor) : Prop :=
  ∀ {A B : Cantor}, seqOracle A ≤ᵀ seqOracle B → A ∈ Q → B ∈ Q

def NullAbove (Q : Set Cantor) (A : Cantor) : Prop :=
  fairCoinMeasure {Y | joinSeq A Y ∈ Q} = 0

theorem joinSeq_turing_mono {A B C D : Cantor}
    (hAC : seqOracle A ≤ᵀ seqOracle C) (hBD : seqOracle B ≤ᵀ seqOracle D) :
    seqOracle (joinSeq A B) ≤ᵀ seqOracle (joinSeq C D) :=
  turingReducible_joinSeq_iff.mpr
    ⟨hAC.trans (turingReducible_left_joinSeq C D),
      hBD.trans (turingReducible_right_joinSeq C D)⟩

theorem joinSeq_assoc_turing_le (A B C : Cantor) :
    seqOracle (joinSeq (joinSeq A B) C) ≤ᵀ seqOracle (joinSeq A (joinSeq B C)) := by
  apply turingReducible_joinSeq_iff.mpr
  constructor
  · apply turingReducible_joinSeq_iff.mpr
    exact ⟨turingReducible_left_joinSeq _ _,
      (turingReducible_left_joinSeq B C).trans (turingReducible_right_joinSeq _ _)⟩
  · exact (turingReducible_right_joinSeq B C).trans (turingReducible_right_joinSeq _ _)

theorem NullAbove.of_turingReducible {Q : Set Cantor} (hQ : TuringUpward Q)
    {A B : Cantor} (hA : NullAbove Q A) (hBA : seqOracle B ≤ᵀ seqOracle A) :
    NullAbove Q B := by
  apply measure_mono_null (t := {Y | joinSeq A Y ∈ Q}) _ hA
  intro Y hY
  exact hQ (joinSeq_turing_mono hBA .rfl) hY

theorem ae_nullAbove_join {Q : Set Cantor} (hQ : TuringUpward Q)
    {A : Cantor} (hA : NullAbove Q A) :
    ∀ᵐ Y ∂fairCoinMeasure, NullAbove Q (joinSeq A Y) := by
  have hp := measurePreserving_joinSeq.preimage_null hA
  have hf := Measure.measure_ae_null_of_prod_null hp
  filter_upwards [hf] with Y hY
  apply measure_mono_null (t := {W | joinSeq A (joinSeq Y W) ∈ Q}) _ hY
  intro W hW
  exact hQ (joinSeq_assoc_turing_le A Y W) hW

theorem nullAbove_false {Q : Set Cantor} (hQ : TuringUpward Q)
    (hnull : fairCoinMeasure Q = 0) : NullAbove Q (fun _ ↦ false) := by
  apply measure_mono_null (t := Q) _ hnull
  intro Y hY
  apply hQ (turingReducible_joinSeq_iff.mpr ⟨?_, .rfl⟩) hY
  apply turingReducible_seqOracle_iff.mpr
  exact ComputableIn.const false

theorem NullAbove.not_mem {Q : Set Cantor} (hQ : TuringUpward Q)
    {A : Cantor} (hA : NullAbove Q A) : A ∉ Q := by
  intro hAQ
  have hu : {Y | joinSeq A Y ∈ Q} = Set.univ := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hQ (turingReducible_left_joinSeq _ _) hAQ
  change fairCoinMeasure {Y | joinSeq A Y ∈ Q} = 0 at hA
  rw [hu, fairCoinMeasure_univ] at hA
  exact one_ne_zero hA

theorem exists_dnc_null_extension {Q : Set Cantor} (hQ : TuringUpward Q)
    {A : Cantor} (hA : NullAbove Q A) (Z : Set ℕ) :
    ∃ Y : Cantor, NullAbove Q (joinSeq A Y) ∧
      IsDNCRelativeTo Z (prefixSampler Y) := by
  have hbad : fairCoinMeasure {Y | ¬ NullAbove Q (joinSeq A Y)} = 0 :=
    ae_nullAbove_join hQ hA
  obtain ⟨Y, hY, hdnc⟩ := exists_dnc_sampler_avoiding Z _ hbad
  exact ⟨Y, not_not.mp hY, hdnc⟩

end BoundedHindman.Separation
