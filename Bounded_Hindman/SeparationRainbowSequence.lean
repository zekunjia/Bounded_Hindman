import Bounded_Hindman.SeparationRainbowCombinatorial

namespace BoundedHindman.Separation

theorem rainbow_sequence_of_viable_states (f : PairColoring)
    (L : ℕ → List ℕ) (a : ℕ → ℕ)
    (hnext : ∀ n, L (n + 1) = a n :: L n)
    (hV : ∀ n, Viable f (L n).toFinset (a n)) :
    StrictMono a ∧ Rainbow f (Set.range a) := by
  have hmem : ∀ n i, i < n → a i ∈ L n := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [hnext]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hin
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih i hin)
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦
    (hV (n + 1)).1 (a n) (List.mem_toFinset.mpr (hmem (n + 1) n (by omega)))
  refine ⟨hmono, ?_⟩
  intro p hp q hq heq
  rcases p with ⟨u, v⟩
  rcases q with ⟨w, z⟩
  obtain ⟨i, hi⟩ := hp.2.1
  obtain ⟨j, hj⟩ := hp.2.2
  obtain ⟨k, hk⟩ := hq.2.1
  obtain ⟨l, hl⟩ := hq.2.2
  let N := max (max i j) (max k l) + 1
  have hN (t : ℕ) (ht : t ≤ max (max i j) (max k l)) :
      a t ∈ insert (a N) ((L N).toFinset : Set ℕ) :=
    Or.inr (List.mem_toFinset.mpr (hmem N t (by dsimp [N]; omega)))
  apply (hV N).2 _ _ heq
  · refine ⟨hp.1, ?_, ?_⟩
    · rw [← hi]
      exact hN i ((le_max_left i j).trans (le_max_left _ _))
    · rw [← hj]
      exact hN j ((le_max_right i j).trans (le_max_left _ _))
  · refine ⟨hq.1, ?_, ?_⟩
    · rw [← hk]
      exact hN k ((le_max_left k l).trans (le_max_right _ _))
    · rw [← hl]
      exact hN l ((le_max_right k l).trans (le_max_right _ _))

end BoundedHindman.Separation
