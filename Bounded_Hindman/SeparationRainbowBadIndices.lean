import Bounded_Hindman.SeparationRainbowEffective

namespace BoundedHindman.Separation

open PaperLib.Computability
open scoped Computability

def BadIndex (f : PairColoring) (L : List ℕ) (j : ℕ) : Prop :=
  ∃ x, x ∈ viableEnum f L j ∧ ¬ Admissible f (insert x L.toFinset)

theorem not_admissible_iff (f : PairColoring) (L : List ℕ) :
    ¬ Admissible f L.toFinset ↔
      ∃ N, ¬ ∃ x, N < x ∧ Viable f L.toFinset x := by
  constructor
  · intro h
    have hfin : {x | Viable f L.toFinset x}.Finite := Set.not_infinite.mp h
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact ⟨N, fun ⟨x, hNx, hx⟩ => (not_lt_of_ge (hN hx)) hNx⟩
  · rintro ⟨N, hN⟩ hInf
    obtain ⟨x, hx, hNx⟩ := hInf.exists_gt N
    exact hN ⟨x, hNx, hx⟩

theorem rePred_not_admissible {Z : Set ℕ} {f : PairColoring}
    (hf : ComputableIn {Z.oracle} f) :
    REPredIn {Z.jump.oracle} (fun L : List ℕ => ¬ Admissible f L.toFinset) := by
  have hV := compPred_viable hf
  have hlt : ComputablePredIn {Z.oracle}
      (fun p : (List ℕ × ℕ) × ℕ => p.1.2 < p.2) :=
    ⟨fun p => decide (p.1.2 < p.2),
      (PrimrecRel.decide Primrec.nat_lt).computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd),
      fun _ => by simp⟩
  have hTail : REPredIn {Z.oracle}
      (fun p : List ℕ × ℕ => ∃ x, p.2 < x ∧ Viable f p.1.toFinset x) :=
    (hlt.and (hV.preimage
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))).rePredIn_exists_nat
  exact (compPred_jump_of_rePred hTail).not.rePredIn_exists_nat.of_eq
    (fun L => (not_admissible_iff f L).symm)

theorem rePred_badIndex {Z : Set ℕ} {f : PairColoring}
    (hf : ComputableIn {Z.oracle} f) :
    REPredIn {Z.jump.oracle} (fun p : List ℕ × ℕ => BadIndex f p.1 p.2) := by
  have hg := (recursive_viableEnum hf).rePredIn_graph
  have hgj : REPredIn {Z.jump.oracle}
      (fun p : (List ℕ × ℕ) × ℕ => p.2 ∈ viableEnum f p.1.1 p.1.2) := by
    unfold REPredIn at hg ⊢
    exact hg.subst (fun _ hk => Set.mem_singleton_iff.mp hk ▸ Z.turingReducible_jump)
  have hfin : REPredIn {Z.jump.oracle} (fun p : (List ℕ × ℕ) × ℕ =>
      ¬ Admissible f (p.2 :: p.1.1).toFinset) := (rePred_not_admissible hf).preimage
    (Primrec.list_cons.computableIn.comp
      (ComputableIn.snd.pair (ComputableIn.fst.comp ComputableIn.fst)))
  have hh : REPredIn {Z.jump.oracle} (fun p : (List ℕ × ℕ) × ℕ =>
      p.2 ∈ viableEnum f p.1.1 p.1.2 ∧ ¬ Admissible f (insert p.2 p.1.1.toFinset)) := by
    simpa only [List.toFinset_cons] using hgj.and hfin
  unfold BadIndex
  rw [Set.oracle_eq_indicator] at hh ⊢
  exact hh.exists_nat

theorem TwoBounded.badIndex_finite_card {f : PairColoring} (h2 : TwoBounded f)
    {L : List ℕ} (hA : Admissible f L.toFinset) :
    {j | BadIndex f L j}.Finite ∧ {j | BadIndex f L j}.ncard ≤ L.length := by
  let v : ℕ → ℕ := Nat.nth (fun n => viableBool f L n = true)
  have hInf : {n | viableBool f L n = true}.Infinite := by simpa [Admissible] using hA
  have hinj : Function.Injective v := Nat.nth_injective hInf
  have hv (j : ℕ) : v j ∈ viableEnum f L j := viableEnum_nth hA j
  have hmaps : Set.MapsTo v {j | BadIndex f L j} (BadExtensions f L.toFinset) := by
    rintro j ⟨x, hx, hbad⟩
    have he : x = v j := Part.mem_unique hx (hv j)
    exact ⟨(mem_viableEnum_iff.mp (hv j)).1, he ▸ hbad⟩
  have hfin := Set.Finite.of_injOn hmaps hinj.injOn (h2.badExtensions_finite hA)
  refine ⟨hfin, (Set.ncard_le_ncard_of_injOn v hmaps hinj.injOn
    (h2.badExtensions_finite hA)).trans ?_⟩
  exact (h2.badExtensions_ncard_le_card hA).trans (List.toFinset_card_le L)

theorem exists_good_viable_index {Z : Set ℕ} {f : PairColoring}
    (hf : ComputableIn {Z.oracle} f) (h2 : TwoBounded f)
    {g : ℕ → ℕ} (hg : Computability.IsDNCRelativeTo Z.jump g) :
    ∃ a : List ℕ → ℕ, ComputableIn {(cantorGraph g).oracle} a ∧
      ∀ L, Admissible f L.toFinset →
        ∃ x, x ∈ viableEnum f L (a L) ∧ Admissible f (insert x L.toFinset) := by
  obtain ⟨a, ha, havoid⟩ := exists_dnc_family_avoidance hg (rePred_badIndex hf)
    List.length Primrec.list_length.to_comp
  refine ⟨a, ha, ?_⟩
  intro L hA
  have hb := h2.badIndex_finite_card hA
  have hnot := havoid L hb.1 hb.2
  refine ⟨Nat.nth (fun n => viableBool f L n = true) (a L), viableEnum_nth hA (a L), ?_⟩
  by_contra hbad
  exact hnot ⟨_, viableEnum_nth hA (a L), hbad⟩

end BoundedHindman.Separation
