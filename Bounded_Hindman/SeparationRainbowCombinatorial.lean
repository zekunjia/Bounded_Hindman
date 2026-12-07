module

public import Bounded_Hindman.SeparationRainbowDefs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

namespace BoundedHindman.Separation

def Viable (f : PairColoring) (F : Finset ℕ) (x : ℕ) : Prop :=
  (∀ a ∈ F, a < x) ∧ Rainbow f (insert x (F : Set ℕ))

def Admissible (f : PairColoring) (F : Finset ℕ) : Prop :=
  {x | Viable f F x}.Infinite

def BadExtensions (f : PairColoring) (F : Finset ℕ) : Set ℕ :=
  {x | Viable f F x ∧ ¬ Admissible f (insert x F)}

theorem admissible_empty (f : PairColoring) : Admissible f ∅ := by
  have he : {x | Viable f ∅ x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨by simp, by simpa using rainbow_singleton f x⟩
  change {x | Viable f ∅ x}.Infinite
  rw [he]
  exact Set.infinite_univ

private theorem pair_insert_top {F : Set ℕ} {d : ℕ}
    (htop : ∀ a ∈ F, a < d) {p : ℕ × ℕ} (hp : p ∈ PairsOf (insert d F)) :
    p ∈ PairsOf F ∨ ∃ a ∈ F, p = (a, d) := by
  by_cases h2 : p.2 = d
  · refine Or.inr ⟨p.1, ?_, by cases p; simpa using h2⟩
    rcases hp.2.1 with h1 | h1
    · exact False.elim (by simpa [PairValid, h1, h2] using hp.1)
    · exact h1
  · have hp2 : p.2 ∈ F := (Set.mem_insert_iff.mp hp.2.2).resolve_left h2
    refine Or.inl ⟨hp.1, ?_, hp2⟩
    rcases hp.2.1 with h1 | h1
    · have := htop p.2 hp2
      have := hp.1
      dsimp [PairValid] at *
      omega
    · exact h1

private theorem rainbow_insert_top {f : PairColoring} {F : Set ℕ} {d : ℕ}
    (htop : ∀ a ∈ F, a < d) (hF : Rainbow f F)
    (hfresh : ∀ a ∈ F, ∀ p ∈ PairsOf F, f (a, d) ≠ f p)
    (hinj : Set.InjOn (fun a ↦ f (a, d)) F) : Rainbow f (insert d F) := by
  intro p hp q hq heq
  rcases pair_insert_top htop hp with hp | ⟨a, ha, rfl⟩ <;>
    rcases pair_insert_top htop hq with hq | ⟨b, hb, rfl⟩
  · exact hF hp hq heq
  · exact False.elim (hfresh b hb p hp heq.symm)
  · exact False.elim (hfresh a ha q hq heq)
  · exact congrArg (fun a ↦ (a, d)) (hinj ha hb heq)

private theorem collision_of_bad {f : PairColoring} {F : Finset ℕ} {c d : ℕ}
    (hc : Viable f F c) (hd : Viable f F d) (hcd : c < d)
    (hbad : ¬ Viable f (insert c F) d)
    (hfresh : ∀ a ∈ insert c (F : Set ℕ), ∀ p ∈ PairsOf (insert c (F : Set ℕ)),
      f (a, d) ≠ f p) :
    ∃ b ∈ F, f (c, d) = f (b, d) := by
  classical
  by_contra h
  push Not at h
  apply hbad
  have htop : ∀ a ∈ insert c (F : Set ℕ), a < d := by
    intro a ha
    rcases ha with rfl | ha
    · exact hcd
    · exact hd.1 a ha
  refine ⟨by simpa using htop, ?_⟩
  simp only [Finset.coe_insert]
  apply rainbow_insert_top htop hc.2 hfresh
  intro a ha b hb heq
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact False.elim (h b hb heq)
  · exact False.elim (h a ha heq.symm)
  · have hp : (a, d) ∈ PairsOf (insert d (F : Set ℕ)) :=
      ⟨hd.1 a ha, Or.inr ha, Or.inl rfl⟩
    have hq : (b, d) ∈ PairsOf (insert d (F : Set ℕ)) :=
      ⟨hd.1 b hb, Or.inr hb, Or.inl rfl⟩
    exact congrArg Prod.fst (hd.2 hp hq heq)

theorem TwoBounded.badExtensions_finset_card_le {f : PairColoring}
    (h2 : TwoBounded f) {F C : Finset ℕ} (hAd : Admissible f F)
    (hC : ∀ c ∈ C, c ∈ BadExtensions f F) : C.card ≤ F.card := by
  classical
  let S : Set ℕ := ↑(F ∪ C)
  have hPairs : (PairsOf S).Finite :=
    ((F ∪ C).finite_toSet.prod (F ∪ C).finite_toSet).subset fun _ h ↦ ⟨h.2.1, h.2.2⟩
  let oldColors : Set ℕ := f '' PairsOf S
  have hColors : oldColors.Finite := hPairs.image f
  let ends : Set ℕ := ⋃ k ∈ oldColors,
    Prod.snd '' {p : ℕ × ℕ | PairValid p ∧ f p = k}
  have hEnds : ends.Finite := hColors.biUnion fun k _ ↦ (h2.finite_fiber k).image Prod.snd
  let dead : Set ℕ := ⋃ c ∈ (C : Set ℕ), {d | Viable f (insert c F) d}
  have hDead : dead.Finite := C.finite_toSet.biUnion fun c hc ↦
    Set.not_infinite.mp (hC c hc).2
  have hBelow : (Set.Iic (C.sup id)).Finite := by
    apply (Finset.range (C.sup id + 1)).finite_toSet.subset
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
  obtain ⟨d, hd, havoid⟩ := hAd.sdiff (hEnds.union (hDead.union hBelow)) |>.nonempty
  have hdV : Viable f F d := hd
  have hnotends : d ∉ ends := fun h ↦ havoid (Or.inl h)
  have hnotdead : d ∉ dead := fun h ↦ havoid (Or.inr (Or.inl h))
  have hdlarge : C.sup id < d := lt_of_not_ge fun h ↦ havoid (Or.inr (Or.inr h))
  have hcd (c : ℕ) (hc : c ∈ C) : c < d := (Finset.le_sup (f := id) hc).trans_lt hdlarge
  have hcollision (c : ℕ) (hc : c ∈ C) : ∃ b ∈ F, f (c, d) = f (b, d) := by
    apply collision_of_bad (hC c hc).1 hdV (hcd c hc)
    · intro hv
      exact hnotdead (Set.mem_iUnion₂.mpr ⟨c, hc, hv⟩)
    · intro a ha p hp heq
      apply hnotends
      have hpS : p ∈ PairsOf S := by
        refine ⟨hp.1, ?_, ?_⟩
        · rcases hp.2.1 with rfl | hm
          · exact Finset.mem_union_right F hc
          · exact Finset.mem_union_left C hm
        · rcases hp.2.2 with rfl | hm
          · exact Finset.mem_union_right F hc
          · exact Finset.mem_union_left C hm
      have had : a < d := by
        rcases ha with ha | ha
        · subst a
          exact hcd _ hc
        · exact hdV.1 a ha
      exact Set.mem_iUnion₂.mpr ⟨f p, ⟨p, hpS, rfl⟩, (a, d), ⟨had, heq⟩, rfl⟩
  choose b hbF hb using hcollision
  apply Finset.card_le_card_of_injOn (fun c ↦ if hc : c ∈ C then b c hc else 0)
  · intro c hc
    change c ∈ C at hc
    change (if hc : c ∈ C then b c hc else 0) ∈ F
    rw [dite_eq_left hc]
    exact hbF c hc
  · intro c hc c' hc' heq
    change c ∈ C at hc
    change c' ∈ C at hc'
    change (if hc : c ∈ C then b c hc else 0) =
      (if hc : c' ∈ C then b c' hc else 0) at heq
    rw [dite_eq_left hc, dite_eq_left hc'] at heq
    have hbb : b c hc = b c' hc' := heq
    have hcb : c ≠ b c hc := ne_of_gt ((hC c hc).1.1 _ (hbF c hc))
    have hcb' : c' ≠ b c hc := by
      rw [hbb]
      exact ne_of_gt ((hC c' hc').1.1 _ (hbF c' hc'))
    have hcolors : f (c, d) = f (c', d) := by rw [hb c hc, hb c' hc', hbb]
    rcases h2 (c, d) (c', d) (b c hc, d) (hcd c hc) (hcd c' hc')
      (hdV.1 _ (hbF c hc)) hcolors (by rw [hb c' hc', hbb]) with h | h | h
    · exact congrArg Prod.fst h
    · exact False.elim (hcb (congrArg Prod.fst h))
    · exact False.elim (hcb' (congrArg Prod.fst h))

theorem TwoBounded.badExtensions_finite {f : PairColoring}
    (h2 : TwoBounded f) {F : Finset ℕ} (hAd : Admissible f F) :
    (BadExtensions f F).Finite := by
  by_contra h
  obtain ⟨C, hC, hcard⟩ := Set.Infinite.exists_subset_card_eq h (F.card + 1)
  have := h2.badExtensions_finset_card_le hAd (fun _ hc ↦ hC hc)
  omega

theorem TwoBounded.badExtensions_ncard_le_card {f : PairColoring}
    (h2 : TwoBounded f) {F : Finset ℕ} (hAd : Admissible f F) :
    (BadExtensions f F).ncard ≤ F.card := by
  classical
  have hfin := h2.badExtensions_finite hAd
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact h2.badExtensions_finset_card_le hAd (by simp)

end BoundedHindman.Separation
