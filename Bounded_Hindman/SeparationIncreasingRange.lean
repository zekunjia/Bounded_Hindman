import Bounded_Hindman.SeparationComputability

namespace BoundedHindman.Separation

open PaperLib.Computability
open scoped Computability

theorem turingReducible_range_of_strictMono {X : Set ℕ} {a : ℕ → ℕ}
    (ha : StrictMono a) (hc : ComputableIn {X.oracle} a) :
    (Set.range a).oracle ≤ᵀ X.oracle := by
  have hbound (i : ℕ) : i ≤ a i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hh := ha (Nat.lt_succ_self i)
      simpa only [Nat.succ_eq_add_one] using Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hh)
  let b : ℕ → Bool := fun n ↦ (List.range (n + 1)).any (fun i ↦ decide (a i = n))
  have hb : ComputableIn {X.oracle} b :=
    comp_list_any (Primrec.list_range.computableIn.comp Primrec.succ.computableIn)
      ((PrimrecRel.decide Primrec.eq).computableIn.comp
        ((hc.comp ComputableIn.snd).pair ComputableIn.fst))
  apply computablePredIn_singleton_iff_turingReducible_oracle.mp
  refine computablePredIn_iff.mpr ⟨b, hb, ?_⟩
  intro n
  simp only [b, List.any_eq_true, List.mem_range, decide_eq_true_eq, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    have hin : i ≤ n := by simpa only [hi] using hbound i
    exact ⟨i, Nat.lt_succ_of_le hin, hi⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

end BoundedHindman.Separation
