module

public import PaperLib.Logic.ReverseMathematics.TuringIdeal
public import Mathlib.Data.Set.Card

@[expose] public section

namespace BoundedHindman.Separation

abbrev PairColoring := ℕ × ℕ → ℕ

def PairValid (p : ℕ × ℕ) : Prop := p.1 < p.2

def PairsOf (H : Set ℕ) : Set (ℕ × ℕ) :=
  {p | PairValid p ∧ p.1 ∈ H ∧ p.2 ∈ H}

def TwoBounded (f : PairColoring) : Prop :=
  ∀ p q r : ℕ × ℕ, PairValid p → PairValid q → PairValid r →
    f p = f q → f q = f r → p = q ∨ p = r ∨ q = r

def Rainbow (f : PairColoring) (H : Set ℕ) : Prop := Set.InjOn f (PairsOf H)

theorem Rainbow.mono {f : PairColoring} {H K : Set ℕ}
    (h : Rainbow f H) (hKH : K ⊆ H) : Rainbow f K := by
  intro p hp q hq hpq
  exact h ⟨hp.1, hKH hp.2.1, hKH hp.2.2⟩
    ⟨hq.1, hKH hq.2.1, hKH hq.2.2⟩ hpq

theorem rainbow_singleton (f : PairColoring) (a : ℕ) : Rainbow f {a} := by
  intro p hp
  have h1 : p.1 = a := hp.2.1
  have h2 : p.2 = a := hp.2.2
  exact False.elim ((ne_of_lt hp.1) (h1.trans h2.symm))

theorem TwoBounded.finite_fiber {f : PairColoring} (hf : TwoBounded f) (c : ℕ) :
    {p : ℕ × ℕ | PairValid p ∧ f p = c}.Finite := by
  classical
  by_contra h
  have hi : {p : ℕ × ℕ | PairValid p ∧ f p = c}.Infinite := h
  obtain ⟨p, hp⟩ := hi.nonempty
  obtain ⟨q, hq, hqp⟩ := hi.exists_notMem_finset {p}
  obtain ⟨r, hr, hrpq⟩ := hi.exists_notMem_finset {p, q}
  have hqp' : q ≠ p := by simpa using hqp
  have hrp : r ≠ p := by
    intro heq
    exact hrpq (by simp [heq])
  have hrq : r ≠ q := by
    intro heq
    exact hrpq (by simp [heq])
  rcases hf p q r hp.1 hq.1 hr.1 (hp.2.trans hq.2.symm) (hq.2.trans hr.2.symm) with
    hpq | hpr | hqr
  · exact hqp' hpq.symm
  · exact hrp hpr.symm
  · exact hrq hqr.symm

def PairColoringIn (S : Set (Set ℕ)) (f : PairColoring) : Prop :=
  IsCodedFunction S (fun p : ℕ => f p.unpair)

def ModelsRRTTwo (S : Set (Set ℕ)) : Prop :=
  ∀ f : PairColoring, PairColoringIn S f → TwoBounded f →
    ∃ H ∈ S, H.Infinite ∧ Rainbow f H

end BoundedHindman.Separation
