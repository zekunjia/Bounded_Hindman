import Bounded_Hindman.SeparationRainbowBadIndices
import Bounded_Hindman.SeparationRecursiveOrbit

namespace BoundedHindman.Separation

open PaperLib.Computability
open scoped Computability

theorem exists_computable_rainbow_states (Z : Set ℕ) (f : PairColoring)
    (hf : ComputableIn {Z.oracle} f) (h2 : TwoBounded f)
    (g : ℕ → ℕ) (hg : Computability.IsDNCRelativeTo Z.jump g) :
    ∃ (L : ℕ → List ℕ) (a : ℕ → ℕ),
      ComputableIn {(Z.turingJoin (cantorGraph g)).oracle} a ∧
      (∀ n, L (n + 1) = a n :: L n) ∧
      (∀ n, Viable f (L n).toFinset (a n)) := by
  classical
  obtain ⟨pick, hpick, hgood⟩ := exists_good_viable_index hf h2 hg
  let J : Set ℕ := Z.turingJoin (cantorGraph g)
  have hfJ : ComputableIn {J.oracle} f := hf.subst
    (fun _ hk => Set.mem_singleton_iff.mp hk ▸
      Set.oracle_turingReducible_turingJoin_left Z (cantorGraph g))
  have hpickJ : ComputableIn {J.oracle} pick := hpick.subst
    (fun _ hk => Set.mem_singleton_iff.mp hk ▸
      Set.oracle_turingReducible_turingJoin_right Z (cantorGraph g))
  let next : List ℕ →. List ℕ :=
    fun L => (viableEnum f L (pick L)).map (fun x => x :: L)
  have hen : RecursiveIn {J.oracle} (fun L => viableEnum f L (pick L)) :=
    (RecursiveIn.bind (ComputableIn.id.pair hpickJ) (recursive_viableEnum hfJ)).of_eq
      (fun L => Part.bind_some _ _)
  have hnextRec : RecursiveIn {J.oracle} next :=
    recursive_map_with_input hen
      (Primrec.list_cons.computableIn.comp (ComputableIn.snd.pair ComputableIn.fst))
  let State := {L : List ℕ // Admissible f L.toFinset}
  let init : State := ⟨[], by simpa using admissible_empty f⟩
  let advance : State → State := fun s =>
    ⟨Classical.choose (hgood s.val s.property) :: s.val,
      by simpa using (Classical.choose_spec (hgood s.val s.property)).2⟩
  let states : ℕ → State := fun n => Nat.rec init (fun _ s => advance s) n
  let L : ℕ → List ℕ := fun n => (states n).val
  let a : ℕ → ℕ := fun n => Classical.choose (hgood (states n).val (states n).property)
  have hnext (n : ℕ) : L (n + 1) = a n :: L n := rfl
  have hmem (n : ℕ) : a n ∈ viableEnum f (L n) (pick (L n)) :=
    (Classical.choose_spec (hgood (states n).val (states n).property)).1
  have hstep (n : ℕ) : L (n + 1) ∈ next (L n) := by
    rw [hnext]
    exact Part.mem_map (fun x => x :: L n) (hmem n)
  have hL : ComputableIn {J.oracle} L := comp_of_recursive_state_orbit hnextRec hstep
  have ha : ComputableIn {J.oracle} a := by
    refine ((Primrec.list_getD 0).computableIn.comp
      ((hL.comp ComputableIn.succ).pair (ComputableIn.const 0))).of_eq fun n => ?_
    simp [hnext]
  exact ⟨L, a, ha, hnext, fun n => (mem_viableEnum_iff.mp (hmem n)).1⟩

end BoundedHindman.Separation
