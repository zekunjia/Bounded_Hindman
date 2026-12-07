import Bounded_Hindman.SeparationRainbowDefs
import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples
import TauCeti.Computability.SingleOracle.Code

namespace BoundedHindman.Separation

open TauCeti.Oracle.Single
open scoped Computability

noncomputable def enumeratedColor (A : Set ℕ) (e : ℕ) : PairColoring := by
  classical
  exact fun p ↦ (Code.eval A.oracle (Code.ofNatCode e) (Nat.pair p.1 p.2)).getOrElse 0

theorem exists_enumeratedColor (A : Set ℕ) (f : PairColoring)
    (hf : ComputableIn {A.oracle} f) : ∃ e, enumeratedColor A e = f := by
  have hc : ComputableIn {A.oracle} (fun n : ℕ ↦ f n.unpair) :=
    hf.comp Primrec.unpair.computableIn
  obtain ⟨d, hd⟩ := Code.exists_code.mp (RecursiveIn.iff_nat.mp hc)
  refine ⟨Code.encodeCode d, ?_⟩
  funext p
  simp only [enumeratedColor, Code.ofNatCode_encodeCode, hd, Nat.unpair_pair]
  exact Part.getOrElse_some _ _

private noncomputable def fairChain {α : Type*} (a : α)
    (step : ℕ → α → α → α) : ℕ → α
  | 0 => a
  | n + 1 => step n (fairChain a step n) (fairChain a step n.unpair.1)
termination_by n => n
decreasing_by
  · omega
  · have := Nat.unpair_left_le n
    omega

def RainbowExtension (P : Set ℕ → Prop) : Prop :=
  ∀ A : Set ℕ, P A → ∀ f : PairColoring,
    ComputableIn {A.oracle} f → TwoBounded f →
    ∃ B : Set ℕ, P B ∧ A.oracle ≤ᵀ B.oracle ∧
      ∃ H : Set ℕ, H.oracle ≤ᵀ B.oracle ∧ H.Infinite ∧ Rainbow f H

private noncomputable def extensionStep {P : Set ℕ → Prop} (hE : RainbowExtension P)
    (n : ℕ) (A C : {X : Set ℕ // P X}) : {X : Set ℕ // P X} := by
  classical
  let f := enumeratedColor C.1 n.unpair.2
  exact if h : ComputableIn {A.1.oracle} f ∧ TwoBounded f then
    ⟨(hE A.1 A.2 f h.1 h.2).choose, (hE A.1 A.2 f h.1 h.2).choose_spec.1⟩
  else A

private theorem extensionStep_spec {P : Set ℕ → Prop} (hE : RainbowExtension P)
    (n : ℕ) (A C : {X : Set ℕ // P X}) :
    A.1.oracle ≤ᵀ (extensionStep hE n A C).1.oracle ∧
    (ComputableIn {A.1.oracle} (enumeratedColor C.1 n.unpair.2) →
      TwoBounded (enumeratedColor C.1 n.unpair.2) →
      ∃ H : Set ℕ, H.oracle ≤ᵀ (extensionStep hE n A C).1.oracle ∧
        H.Infinite ∧ Rainbow (enumeratedColor C.1 n.unpair.2) H) := by
  classical
  unfold extensionStep
  dsimp only
  split_ifs with h
  · exact ⟨(hE _ A.2 _ h.1 h.2).choose_spec.2.1,
      fun _ _ ↦ (hE _ A.2 _ h.1 h.2).choose_spec.2.2⟩
  · exact ⟨.rfl, fun hc hb ↦ False.elim (h ⟨hc, hb⟩)⟩

theorem exists_rainbow_chain {P : Set ℕ → Prop}
    (h0 : P ∅) (hE : RainbowExtension P) :
    ∃ A : ℕ → Set ℕ, (∀ n, P (A n)) ∧
      (∀ n, (A n).oracle ≤ᵀ (A (n + 1)).oracle) ∧
      ModelsRRTTwo (chainOmegaModel A) := by
  let Z := fairChain (⟨∅, h0⟩ : {X : Set ℕ // P X}) (extensionStep hE)
  let A : ℕ → Set ℕ := fun n ↦ (Z n).1
  have hstep (n : ℕ) : Z (n + 1) = extensionStep hE n (Z n) (Z n.unpair.1) := by
    exact fairChain.eq_2 _ _ n
  have hchain (n : ℕ) : (A n).oracle ≤ᵀ (A (n + 1)).oracle := by
    change (Z n).1.oracle ≤ᵀ (Z (n + 1)).1.oracle
    rw [hstep]
    exact (extensionStep_spec hE n (Z n) (Z n.unpair.1)).1
  refine ⟨A, fun n ↦ (Z n).2, hchain, ?_⟩
  intro f hf htwo
  obtain ⟨s, hs⟩ := isCodedFunction_chainOmegaModel_iff.mp hf
  have hs' : ComputableIn {(A s).oracle} f := by
    have hc := hs.comp Primrec₂.natPair.computableIn₂
    exact hc.of_eq fun p ↦ by simp [Nat.unpair_pair]
  obtain ⟨e, he⟩ := exists_enumeratedColor (A s) f hs'
  let n := Nat.pair s e
  have hsn : s ≤ n := Nat.left_le_pair s e
  have hcomp : ComputableIn {(A n).oracle} f :=
    hs'.subst (by simpa using turingReducible_of_le hchain hsn)
  have hcolor : enumeratedColor (Z n.unpair.1).1 n.unpair.2 = f := by
    simpa only [n, Nat.unpair_pair] using he
  have hw := (extensionStep_spec hE n (Z n) (Z n.unpair.1)).2
    (hcolor.symm ▸ hcomp) (hcolor.symm ▸ htwo)
  obtain ⟨H, hH, hInf, hRain⟩ := hw
  refine ⟨H, ?_, hInf, hcolor ▸ hRain⟩
  exact ⟨n + 1, by simpa only [A, hstep] using hH⟩

end BoundedHindman.Separation
