module

public import Bounded_Hindman.SeparationRainbowDNC
public import Bounded_Hindman.SeparationRainbowCombinatorial
public import Mathlib.Data.Nat.Nth

import all PaperLib.Computability.TuringDegree.SingleOracle.Enumeration

@[expose] public section

namespace BoundedHindman.Separation

set_option maxHeartbeats 1000000

open PaperLib.Computability
open scoped Computability

variable {O : Set (ℕ →. ℕ)}

theorem comp_list_all {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {l : α → List β} {b : α → β → Bool}
    (hl : ComputableIn O l) (hb : ComputableIn₂ O b) :
    ComputableIn O (fun a => (l a).all (b a)) := by
  have hm := comp_list_map hl hb
  refine ((Primrec.list_all Primrec.id Primrec.snd.to₂).computableIn.comp hm).of_eq fun a => ?_
  simp [Function.comp_def]

def listEdges (L : List ℕ) : List (ℕ × ℕ) := L ×ˢ L

def edgeConflict (f : PairColoring) (p q : ℕ × ℕ) : Bool :=
  decide (p.1 < p.2) && decide (q.1 < q.2) && (f p == f q) && !(p == q)

def rainbowBool (f : PairColoring) (L : List ℕ) : Bool :=
  !((listEdges L).any fun p => (listEdges L).any fun q => edgeConflict f p q)

def viableBool (f : PairColoring) (L : List ℕ) (x : ℕ) : Bool :=
  (L.all fun a => decide (a < x)) && rainbowBool f (x :: L)

@[simp] theorem edgeConflict_eq_true (f : PairColoring) (p q : ℕ × ℕ) :
    edgeConflict f p q = true ↔ PairValid p ∧ PairValid q ∧ f p = f q ∧ p ≠ q := by
  simp [edgeConflict, PairValid, and_assoc]

@[simp] theorem rainbowBool_eq_true (f : PairColoring) (L : List ℕ) :
    rainbowBool f L = true ↔ Rainbow f (L.toFinset : Set ℕ) := by
  constructor
  · intro h p hp q hq heq
    by_contra hne
    have hpL : p ∈ listEdges L := List.mem_product.mpr
      ⟨by simpa using hp.2.1, by simpa using hp.2.2⟩
    have hqL : q ∈ listEdges L := List.mem_product.mpr
      ⟨by simpa using hq.2.1, by simpa using hq.2.2⟩
    have hbad : (listEdges L).any (fun p =>
        (listEdges L).any (fun q => edgeConflict f p q)) = true :=
      List.any_eq_true.mpr ⟨p, hpL,
        List.any_eq_true.mpr ⟨q, hqL, (edgeConflict_eq_true _ _ _).mpr
          ⟨hp.1, hq.1, heq, hne⟩⟩⟩
    have hfalse : false = true := by simpa only [rainbowBool, hbad, Bool.not_true] using h
    cases hfalse
  · intro h
    have hgood : (listEdges L).any (fun p =>
        (listEdges L).any (fun q => edgeConflict f p q)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hbad
      obtain ⟨p, hp, hqbad⟩ := List.any_eq_true.mp hbad
      obtain ⟨q, hq, hconf⟩ := List.any_eq_true.mp hqbad
      have hpL : p.1 ∈ L ∧ p.2 ∈ L := List.mem_product.mp hp
      have hqL : q.1 ∈ L ∧ q.2 ∈ L := List.mem_product.mp hq
      obtain ⟨hpv, hqv, heq, hne⟩ := (edgeConflict_eq_true _ _ _).mp hconf
      exact hne (h ⟨hpv, by simpa using hpL.1, by simpa using hpL.2⟩
        ⟨hqv, by simpa using hqL.1, by simpa using hqL.2⟩ heq)
    simp only [rainbowBool, hgood, Bool.not_false]

@[simp] theorem viableBool_eq_true (f : PairColoring) (L : List ℕ) (x : ℕ) :
    viableBool f L x = true ↔ Viable f L.toFinset x := by
  simp [viableBool, Viable, List.all_eq_true]

attribute [local irreducible] edgeConflict rainbowBool viableBool

theorem comp_listEdges : ComputableIn O listEdges := by
  have h : Primrec (fun L : List ℕ => L.flatMap (fun a => L.map (fun b => (a, b)))) :=
    Primrec.list_flatMap Primrec.id
      (Primrec.list_map Primrec.fst
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  exact h.computableIn

theorem comp_edgeConflict {f : PairColoring} (hf : ComputableIn O f) :
    ComputableIn₂ O (edgeConflict f) := by
  have hp : ComputableIn O (fun v : (ℕ × ℕ) × (ℕ × ℕ) => decide (v.1.1 < v.1.2)) :=
    (PrimrecRel.decide Primrec.nat_lt).computableIn.comp ComputableIn.fst
  have hq : ComputableIn O (fun v : (ℕ × ℕ) × (ℕ × ℕ) => decide (v.2.1 < v.2.2)) :=
    (PrimrecRel.decide Primrec.nat_lt).computableIn.comp ComputableIn.snd
  have he := Primrec.beq.computableIn.comp
    ((hf.comp ComputableIn.fst).pair (hf.comp ComputableIn.snd))
  have hn : ComputableIn O (fun v : (ℕ × ℕ) × (ℕ × ℕ) => !(v.1 == v.2)) :=
    Primrec.not.computableIn.comp Primrec.beq.computableIn
  unfold edgeConflict
  exact Primrec.and.computableIn.comp
    ((Primrec.and.computableIn.comp
      ((Primrec.and.computableIn.comp (hp.pair hq)).pair he)).pair hn)

theorem comp_rainbowBool {f : PairColoring} (hf : ComputableIn O f) :
    ComputableIn O (rainbowBool f) := by
  unfold rainbowBool
  have hinner : ComputableIn₂ O
      (fun L p => (listEdges L).any (fun q => edgeConflict f p q)) :=
    comp_list_any (comp_listEdges.comp ComputableIn.fst)
      ((comp_edgeConflict hf).comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd))
  exact Primrec.not.computableIn.comp (comp_list_any comp_listEdges hinner)

theorem comp_viableBool {f : PairColoring} (hf : ComputableIn O f) :
    ComputableIn₂ O (viableBool f) := by
  unfold viableBool
  have hlt : ComputableIn₂ O (fun v : List ℕ × ℕ => fun a : ℕ => decide (a < v.2)) :=
    (PrimrecRel.decide Primrec.nat_lt).computableIn.comp
      (ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst))
  exact Primrec.and.computableIn.comp
    ((comp_list_all ComputableIn.fst hlt).pair
      ((comp_rainbowBool hf).comp
        (Primrec.list_cons.computableIn.comp (ComputableIn.snd.pair ComputableIn.fst))))

theorem compPred_viable {f : PairColoring} (hf : ComputableIn O f) :
    ComputablePredIn O (fun p : List ℕ × ℕ => Viable f p.1.toFinset p.2) :=
  ⟨fun p => viableBool f p.1 p.2, comp_viableBool hf,
    fun _ => (viableBool_eq_true _ _ _).symm⟩

def viableRank (f : PairColoring) (L : List ℕ) (x : ℕ) : ℕ :=
  ((List.range x).filter (viableBool f L)).length

def viableEnum (f : PairColoring) (L : List ℕ) (j : ℕ) : Part ℕ :=
  Nat.rfind fun x => Part.some (viableBool f L x && decide (viableRank f L x = j))

theorem comp_viableRank {f : PairColoring} (hf : ComputableIn O f) :
    ComputableIn₂ O (viableRank f) :=
  Primrec.list_length.computableIn.comp
    (comp_list_filter (Primrec.list_range.computableIn.comp ComputableIn.snd)
      ((comp_viableBool hf).comp
        ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)))

attribute [local irreducible] viableRank

theorem recursive_viableEnum {f : PairColoring} (hf : ComputableIn O f) :
    RecursiveIn O (fun p : List ℕ × ℕ => viableEnum f p.1 p.2) := by
  unfold viableEnum
  apply rec_find_nat (b := fun p : (List ℕ × ℕ) × ℕ =>
    viableBool f p.1.1 p.2 && decide (viableRank f p.1.1 p.2 = p.1.2))
  exact Primrec.and.computableIn.comp
    (((comp_viableBool hf).comp
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)).pair
      ((PrimrecRel.decide Primrec.eq).computableIn.comp
        (((comp_viableRank hf).comp
          ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)).pair
            (ComputableIn.snd.comp ComputableIn.fst))))

theorem viableRank_eq_count (f : PairColoring) (L : List ℕ) (x : ℕ) :
    viableRank f L x = Nat.count (fun n => viableBool f L n = true) x := by
  simp [viableRank, Nat.count, List.countP_eq_length_filter]

theorem mem_viableEnum_iff {f : PairColoring} {L : List ℕ} {j x : ℕ} :
    x ∈ viableEnum f L j ↔ Viable f L.toFinset x ∧ viableRank f L x = j := by
  constructor
  · intro h
    have hx := (@Nat.mem_rfind (fun n => Part.some
      (viableBool f L n && decide (viableRank f L n = j))) x).mp h
    simpa only [Bool.and_eq_true, decide_eq_true_eq, viableBool_eq_true] using
      (Part.mem_some_iff.mp hx.1).symm
  · rintro ⟨hx, hr⟩
    apply (@Nat.mem_rfind (fun n => Part.some
      (viableBool f L n && decide (viableRank f L n = j))) x).mpr
    refine ⟨by simp [hr, (viableBool_eq_true _ _ _).2 hx], ?_⟩
    intro y hy
    apply Part.mem_some_iff.mpr
    symm
    apply Bool.eq_false_iff.mpr
    intro h
    have hh : Viable f L.toFinset y ∧ viableRank f L y = j := by simpa using h
    have hyc := Nat.nth_count (p := fun n => viableBool f L n = true)
      ((viableBool_eq_true _ _ _).2 hh.1)
    have hxc := Nat.nth_count (p := fun n => viableBool f L n = true)
      ((viableBool_eq_true _ _ _).2 hx)
    rw [← viableRank_eq_count, hh.2] at hyc
    rw [← viableRank_eq_count, hr] at hxc
    omega

theorem viableEnum_nth {f : PairColoring} {L : List ℕ}
    (hA : Admissible f L.toFinset) (j : ℕ) :
    Nat.nth (fun n => viableBool f L n = true) j ∈ viableEnum f L j := by
  have hInf : {n | viableBool f L n = true}.Infinite := by simpa [Admissible] using hA
  apply mem_viableEnum_iff.mpr
  exact ⟨(viableBool_eq_true _ _ _).mp (Nat.nth_mem_of_infinite hInf j),
    (viableRank_eq_count _ _ _).trans (Nat.count_nth_of_infinite hInf j)⟩

theorem viableEnum_injective {f : PairColoring} {L : List ℕ} {j k x : ℕ}
    (hj : x ∈ viableEnum f L j) (hk : x ∈ viableEnum f L k) : j = k :=
  (mem_viableEnum_iff.mp hj).2.symm.trans (mem_viableEnum_iff.mp hk).2

end BoundedHindman.Separation
