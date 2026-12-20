import Bounded_Hindman.ReturnClassBase

namespace BoundedHindman.ReturnClass

open ExpArith ReindexAction

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

/-- Restrict the action to the even times. -/
def twice (A : ReindexAction M S) : ReindexAction M S := A.timeScale 2

theorem twice_act (h : ModelsACA0 M S) (A : ReindexAction M S)
    (n : M) (w : CodedWord M S 3) :
    (twice A).act h n w = A.act h (2*n) w := rfl

private theorem missed_prefix (T : WordTree M S 3 2)
    (v : CodedWord M S 3) (hv : ¬ T.HasPath v) :
    ∃ n : M, ∀ w, T.HasPath w → ¬ WordAgree w v n := by
  obtain ⟨n, hn⟩ := not_forall.mp hv
  refine ⟨n, ?_⟩
  intro w hw hmatch
  obtain ⟨d, hd, hmem⟩ := hw n
  exact hn ⟨d, ⟨hd.1, fun i hi ↦ (hd.2 i hi).trans (hmatch i hi)⟩, hmem⟩

/-- A minimal component for the even action and its one-step image are
both minimal for that action. Their union contains a dense forward orbit
for the original action, hence the whole original system. -/
theorem Minimal.twice (h : ModelsACA0 M S) {A : ReindexAction M S}
    {v : CodedWord M S 3} (hv : Minimal h A v) : Minimal h (ReturnClass.twice A) v := by
  obtain ⟨T, hv, hi, hr⟩ := hv
  let B := ReturnClass.twice A
  have hB : T.ForwardInvariant h B := fun x hx n ↦ hi x hx (2*n)
  obtain ⟨U, hU, hsub, hUi, hUr, _⟩ := B.exists_minimal_subsystem h three_width T
    (T.unbounded_of_hasPath h.1.1.1 hv) hB
  by_cases hvU : U.HasPath v
  · exact ⟨U, hvU, hUi, hUr⟩
  let f := A.atTime 1
  have hcomm : f.Semiconjugates B B := by
    intro n i
    change A.idx (2*n) (A.idx 1 i) = A.idx 1 (A.idx (2*n) i)
    rw [← A.idx_add, add_comm, A.idx_add]
  refine ⟨f.imageTree h U, ?_, f.image_forwardInvariant h three_width U hcomm hUi,
    f.image_uniform_returns h U hcomm hUr⟩
  by_contra hvI
  obtain ⟨L, hL⟩ := missed_prefix U v hvU
  obtain ⟨K, hK⟩ := missed_prefix _ v hvI
  obtain ⟨w, hw⟩ := U.hasPath_of_unbounded h hU
  obtain ⟨n, hn⟩ := hr.denseOrbits h three_width T A w (hsub _ hw) v hv (max L K)
  let m := divM n 2
  have hm : U.HasPath (A.act h (2*m) w) := hUi _ hw m
  have hsplit : 2*m + modM n 2 = n := mul_divM_add_modM h.1.1.1 ExpArith.two_pos
  have hbit : modM n 2 ≤ 1 := by
    apply ExpArith.lt_add_one_iff.mp
    rw [one_add_one_eq_two]
    exact modM_lt h.1.1.1 ExpArith.two_pos
  rcases lt_or_eq_of_le hbit with h0 | h1
  · have he : modM n 2 = 0 := by
      apply le_antisymm _ zero_le
      apply ExpArith.lt_add_one_iff.mp
      simpa only [zero_add] using h0
    rw [he, add_zero] at hsplit
    rw [← hsplit] at hn
    exact hL _ hm (hn.mono (le_max_left ..))
  · rw [h1, add_comm] at hsplit
    rw [← hsplit, A.act_add] at hn
    exact hK _ (f.image_hasPath_of_map h three_width U hm) (hn.mono (le_max_right ..))

end BoundedHindman.ReturnClass
