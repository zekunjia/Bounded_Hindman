import Bounded_Hindman.VisitSections

/-! Restricting a positive set of sums to allow a change of one orbit.
We use a common cutoff on the new orbit to keep the intersection large. -/

namespace BoundedHindman.VisitCount

open ExpArith ReindexAction Filter

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

private theorem transfer_estimate {n K g b c d : M}
    (hg : n ≤ K * g) (ho : g+b ≤ c+d)
    (hu : (4*K)*c ≤ (4*K)*b+n+n) : n ≤ (4*K)*d := by
  have h1 : (4*K)*g + (4*K)*b ≤ (4*K)*b+n+n+(4*K)*d := by
    rw [← mul_add]
    exact (mul_le_mul_right ho (4*K)).trans (by rw [mul_add]; exact add_le_add hu le_rfl)
  have h2 : (4*K)*g ≤ n+n+(4*K)*d := by
    apply le_of_add_le_add_left (a := (4*K)*b)
    simpa only [add_comm, add_assoc, add_left_comm] using h1
  have h3 : n+n+n ≤ (4*K)*g := by
    calc
      _ ≤ K*g + K*g + K*g := add_le_add (add_le_add hg hg) hg
      _ ≤ K*g + K*g + K*g + K*g := le_self_add
      _ = _ := by ring
  exact le_of_add_le_add_left (a := n+n) (h3.trans h2)

private theorem transfer_at (h : ModelsACA0 M S) (T : WordTree M S 3 2)
    (hinv : T.ForwardInvariant h oneSidedShift)
    (hret : T.UniformCylinderReturns h oneSidedShift)
    (u : M) (p p' q : CodedWord M S 3) (hp : T.HasPath p) (hp' : T.HasPath p')
    (G : M → Prop) (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0)))
    (l : M) (hl : ∀ t, G t → Hit h u p q l t)
    {N : M → M} {K : M} (hN : ∀ i, i < N i) (hgN : ∀ i, N i ≤ K * count G (N i))
    (bal : Balanced h u p q N) (he : Near h T u q N (4*K) p p') :
    ∃ G' : M → Prop, ArithDefinable S (fun v : Fin 1 → M ↦ G' (v 0)) ∧ Positive G' ∧
      (∀ t, G' t → G t) ∧ ∃ L : M, ∀ t, G' t → Hit h u p' q L t := by
  obtain ⟨B, hB⟩ := bal.uniform hN hinv hp hret (4*K)
  let L := max l B
  obtain ⟨m, hm⟩ := he L p' hp'
  have hleft := arith_hit h u p q L
  have hright := arith_hit h u p' q L
  let G' := fun i ↦ G i ∧ Hit h u p' q L i
  refine ⟨G', hG.and hright, ⟨4*K, ?_⟩, fun _ ht ↦ ht.1, L, fun _ ht ↦ ht.2⟩
  intro a
  obtain ⟨i, ⟨hi, hu⟩, hai⟩ := ((hm.and (hB p' hp' m p' hp')).and
    (eventually_ge_atTop a)).exists
  refine ⟨N i, hai.trans_lt (hN i), ?_⟩
  have hmono := mono h (P := fun t ↦ G t ∨ Hit h u p' q L t)
    (Q := fun t ↦ Hit h u p q L t ∨ Hit h u p' q L t)
    (hG.or hright) (hleft.or hright) (N i)
    (fun t _ ht ↦ ht.imp_left (fun hg ↦ (hl t hg).mono (le_max_left ..)))
  have hinc := (union_overlap h hG hright (N i)).trans (add_le_add hmono le_rfl)
  have hstep := count_hit_mono h u p' q (N i) (le_max_right l B)
  exact transfer_estimate (hgN i) hinc (hi.trans (add_le_add
    (hu.trans (add_le_add (mul_le_mul_right hstep (4*K)) le_rfl)) le_rfl))

/-- Changing the first coordinate to an equivalent word preserves a positive
set of common sums.  The new bound is fixed before the new set of times. -/
theorem transfer (h : ModelsACA0 M S) (T : WordTree M S 3 2)
    (hinv : T.ForwardInvariant h oneSidedShift)
    (hret : T.UniformCylinderReturns h oneSidedShift)
    (u : M) (p p' q : CodedWord M S 3) (hp : T.HasPath p) (hp' : T.HasPath p')
    (hr : ReturnEq h T p p')
    (G : M → Prop) (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0)))
    (hg : Positive G) (l : M) (hl : ∀ t, G t → Hit h u p q l t) :
    ∃ G' : M → Prop, ArithDefinable S (fun v : Fin 1 → M ↦ G' (v 0)) ∧ Positive G' ∧
      (∀ t, G' t → G t) ∧ ∃ L : M, ∀ t, G' t → Hit h u p' q L t := by
  obtain ⟨N, K, hN, hgN, bal⟩ := balanced_lengths h u p q G hG hg
  have he := hr (bal.returnTest hN hinv hp hret) (4*K)
  exact transfer_at h T hinv hret u p p' q hp hp' G hG l hl hN hgN bal he

end BoundedHindman.VisitCount
