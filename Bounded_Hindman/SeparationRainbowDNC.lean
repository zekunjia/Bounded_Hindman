module

public import Bounded_Hindman.SeparationComputability
public import PaperLib.Computability.BushyTree.Dnc
public import TauCeti.Computability.SingleOracle.Recursion
public import TauCeti.Computability.SingleOracle.Relative
public import Mathlib.Data.List.GetD

import all PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
import all PaperLib.Computability.BushyTree.Dnc
import TauCeti.Data.PFun.Basic

@[expose] public section

namespace BoundedHindman.Separation

set_option maxHeartbeats 1000000

open TauCeti.Oracle.Single PaperLib.Computability Encodable
open scoped Computability

def OracleDomain (X : Set ℕ) (e : ℕ) : Set ℕ :=
  {x | (Code.eval X.oracle (Code.ofNatCode e) x).Dom}

noncomputable def domainHit (X : Set ℕ) (e t : ℕ) : Bool :=
  (Code.evaln (fun z => some (X.indicator 1 z)) t.unpair.2
    (Code.ofNatCode e) t.unpair.1).isSome

noncomputable def firstDomainHit (X : Set ℕ) (e t : ℕ) : Bool :=
  domainHit X e t && !((List.range t).any fun u =>
    (u.unpair.1 == t.unpair.1) && domainHit X e u)

noncomputable def domainList (X : Set ℕ) (e s : ℕ) : List ℕ :=
  ((List.range s).filter (firstDomainHit X e)).map (fun t => t.unpair.1)

theorem domainHit_sound {X : Set ℕ} {e t : ℕ} (h : domainHit X e t = true) :
    t.unpair.1 ∈ OracleDomain X e := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  exact Part.dom_iff_mem.mpr ⟨d.output, Code.evaln_sound hd (by
    intro z _ y hy
    simpa using Option.some.inj hy.symm)⟩

theorem domainHit_complete {X : Set ℕ} {e x : ℕ} (h : x ∈ OracleDomain X e) :
    ∃ t, t.unpair.1 = x ∧ domainHit X e t = true := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp h
  obtain ⟨k, d, hd, _⟩ := Code.exists_evaln_eq_some_of_mem_eval
    (σ := fun z => some (X.indicator 1 z)) (by intro z v hv; simpa [eq_comm] using hv) hy
  exact ⟨Nat.pair x k, by simp, by simp [domainHit, hd]⟩

theorem firstDomainHit_iff {X : Set ℕ} {e t : ℕ} :
    firstDomainHit X e t = true ↔ domainHit X e t = true ∧
      ∀ u < t, u.unpair.1 = t.unpair.1 → domainHit X e u = false := by
  simp [firstDomainHit, Bool.and_eq_true, Bool.not_eq_true, List.any_eq_false]

theorem firstDomainHit_unique {X : Set ℕ} {e s t : ℕ}
    (hs : firstDomainHit X e s = true) (ht : firstDomainHit X e t = true)
    (hv : s.unpair.1 = t.unpair.1) : s = t := by
  obtain ⟨hs, hs'⟩ := firstDomainHit_iff.mp hs
  obtain ⟨ht, ht'⟩ := firstDomainHit_iff.mp ht
  rcases lt_trichotomy s t with h | h | h
  · have := ht' s h hv
    simp [hs] at this
  · exact h
  · have := hs' t h hv.symm
    simp [ht] at this

theorem exists_firstDomainHit {X : Set ℕ} {e x : ℕ} (h : x ∈ OracleDomain X e) :
    ∃ t, t.unpair.1 = x ∧ firstDomainHit X e t = true := by
  classical
  obtain hex := domainHit_complete h
  let t := Nat.find hex
  obtain ⟨htx, ht⟩ := Nat.find_spec hex
  refine ⟨t, htx, firstDomainHit_iff.mpr ⟨ht, ?_⟩⟩
  intro u hut hux
  apply Bool.eq_false_iff.mpr
  intro hu
  exact Nat.find_min hex hut ⟨hux.trans htx, hu⟩

theorem domainList_nodup (X : Set ℕ) (e s : ℕ) : (domainList X e s).Nodup := by
  apply List.Nodup.map_on
  · intro u hu v hv huv
    exact firstDomainHit_unique (List.mem_filter.mp hu).2 (List.mem_filter.mp hv).2 huv
  · exact List.nodup_range.filter _

theorem domainList_subset (X : Set ℕ) (e s : ℕ) :
    ∀ x ∈ domainList X e s, x ∈ OracleDomain X e := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact domainHit_sound (firstDomainHit_iff.mp (List.mem_filter.mp ht).2).1

theorem domainList_succ (X : Set ℕ) (e s : ℕ) :
    domainList X e (s + 1) = domainList X e s ++
      if firstDomainHit X e s then [s.unpair.1] else [] := by
  cases h : firstDomainHit X e s <;>
    simp [domainList, List.range_succ, List.filter_append, h]

theorem domainList_prefix {X : Set ℕ} {e s t : ℕ} (h : s ≤ t) :
    domainList X e s <+: domainList X e t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih =>
    exact ih.trans (by rw [domainList_succ]; exact List.prefix_append _ _)

theorem domainList_getD_agree {X : Set ℕ} {e s t j : ℕ}
    (hs : j < (domainList X e s).length) (ht : j < (domainList X e t).length) :
    (domainList X e s).getD j 0 = (domainList X e t).getD j 0 := by
  rcases le_total s t with h | h
  · obtain ⟨l, hl⟩ := domainList_prefix h
    rw [← hl, List.getD_append _ _ _ _ hs]
  · obtain ⟨l, hl⟩ := domainList_prefix h
    rw [← hl, List.getD_append _ _ _ _ ht]

theorem comp_domainHit (X : Set ℕ) : ComputableIn₂ {X.oracle} (domainHit X) := by
  have ho : ComputableIn₂ {X.oracle} (fun (_ : ℕ) z => X.indicator 1 z) :=
    X.computableIn_indicator.comp ComputableIn.snd
  have hc : ComputableIn {X.oracle} (fun p : ℕ × ℕ => Code.ofNatCode p.1) := by
    simpa only [Code.ofNatCode_eq] using
      ((Primrec.ofNat Code).computableIn.comp ComputableIn.fst :
        ComputableIn {X.oracle} (fun p : ℕ × ℕ => Denumerable.ofNat Code p.1))
  exact Primrec.option_isSome.computableIn.comp
    ((Code.computableIn_evaln ho).comp ((ComputableIn.const 0).pair
      (((Primrec.snd.comp Primrec.unpair).computableIn.comp ComputableIn.snd).pair
        (hc.pair ((Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.snd)))))

theorem comp_firstDomainHit (X : Set ℕ) : ComputableIn₂ {X.oracle} (firstDomainHit X) := by
  have hb : ComputableIn₂ {X.oracle} (fun p : ℕ × ℕ => fun u : ℕ =>
      (u.unpair.1 == p.2.unpair.1) && domainHit X p.1 u) :=
    Primrec.and.computableIn.comp
      ((Primrec.beq.computableIn.comp
        (((Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.snd).pair
          ((Primrec.fst.comp Primrec.unpair).computableIn.comp
            (ComputableIn.snd.comp ComputableIn.fst)))).pair
        ((comp_domainHit X).comp ((ComputableIn.fst.comp ComputableIn.fst).pair
          ComputableIn.snd)))
  have ha := comp_list_any (Primrec.list_range.computableIn.comp ComputableIn.snd) hb
  exact Primrec.and.computableIn.comp
    ((comp_domainHit X).pair (Primrec.not.computableIn.comp ha))

attribute [local irreducible] domainHit firstDomainHit

theorem comp_domainList (X : Set ℕ) : ComputableIn₂ {X.oracle} (domainList X) := by
  have hh : ComputableIn {X.oracle} (fun p : ℕ × ℕ => firstDomainHit X p.1 p.2) :=
    comp_firstDomainHit X
  have ha : ComputableIn {X.oracle} (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2)) :=
    (ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd
  have hp : ComputableIn₂ {X.oracle} (fun p : ℕ × ℕ => fun t : ℕ => firstDomainHit X p.1 t) :=
    hh.comp ha
  have hl : ComputableIn {X.oracle} (fun p : ℕ × ℕ =>
      (List.range p.2).filter (firstDomainHit X p.1)) :=
    comp_list_filter (Primrec.list_range.computableIn.comp ComputableIn.snd) hp
  have hm : Primrec (fun l : List ℕ => l.map (fun t => t.unpair.1)) :=
    Primrec.list_map Primrec.id
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂
  change ComputableIn {X.oracle} (fun p : ℕ × ℕ =>
    ((List.range p.2).filter (firstDomainHit X p.1)).map (fun t => t.unpair.1))
  exact hm.computableIn.comp hl

attribute [local irreducible] domainList

def DomainEntry (X : Set ℕ) (p x : ℕ) : Prop :=
  ∃ s, p.unpair.2 < (domainList X p.unpair.1 s).length ∧
    (domainList X p.unpair.1 s).getD p.unpair.2 0 = x

theorem DomainEntry.unique {X : Set ℕ} {p x y : ℕ}
    (hx : DomainEntry X p x) (hy : DomainEntry X p y) : x = y := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  exact hxs.symm.trans ((domainList_getD_agree hs ht).trans hyt)

theorem DomainEntry.mem_domain {X : Set ℕ} {p x : ℕ} (hx : DomainEntry X p x) :
    x ∈ OracleDomain X p.unpair.1 := by
  obtain ⟨s, hs, rfl⟩ := hx
  apply domainList_subset X p.unpair.1 s
  rw [List.getD_eq_getElem _ _ hs]
  exact List.getElem_mem hs

theorem exists_domainEntry_lt {X : Set ℕ} {e x n : ℕ}
    (hfin : (OracleDomain X e).Finite) (hcard : (OracleDomain X e).ncard ≤ n)
    (hx : x ∈ OracleDomain X e) :
    ∃ j < n, DomainEntry X (Nat.pair e j) x := by
  obtain ⟨t, htx, ht⟩ := exists_firstDomainHit hx
  let j := (domainList X e t).length
  have hs : domainList X e (t + 1) = domainList X e t ++ [x] := by
    rw [domainList_succ, ht]
    simpa using congrArg (fun u => domainList X e t ++ [u]) htx
  have hc : j + 1 ≤ (OracleDomain X e).ncard := by
    calc
      j + 1 = (domainList X e (t + 1)).toFinset.card := by
        rw [List.toFinset_card_of_nodup (domainList_nodup X e (t + 1)), hs]
        simp [j]
      _ = ((domainList X e (t + 1)).toFinset : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ (OracleDomain X e).ncard := Set.ncard_le_ncard (by
        intro y hy
        exact domainList_subset X e (t + 1) y (List.mem_toFinset.mp hy)) hfin
  refine ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hc.trans hcard), t + 1, ?_, ?_⟩
  · simp only [Nat.unpair_pair, hs, List.length_append, List.length_singleton]
    exact Nat.lt_succ_self j
  · simp only [Nat.unpair_pair, hs]
    simp [j]

theorem rePredIn_domainEntry (X : Set ℕ) :
    REPredIn {X.oracle} (fun q : ℕ × ℕ => DomainEntry X q.1 q.2) := by
  have hl : ComputableIn {X.oracle} (fun p : (ℕ × ℕ) × ℕ =>
      domainList X p.1.1.unpair.1 p.2) := by
    have hd : ComputableIn {X.oracle} (fun q : ℕ × ℕ => domainList X q.1 q.2) :=
      comp_domainList X
    have ha : ComputableIn {X.oracle} (fun p : (ℕ × ℕ) × ℕ => (p.1.1.unpair.1, p.2)) :=
      ((Primrec.fst.comp Primrec.unpair).computableIn.comp
        (ComputableIn.fst.comp ComputableIn.fst)).pair ComputableIn.snd
    exact hd.comp ha
  have hj : ComputableIn {X.oracle} (fun p : (ℕ × ℕ) × ℕ => p.1.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).computableIn.comp
      (ComputableIn.fst.comp ComputableIn.fst)
  have hb : ComputableIn {X.oracle} (fun p : (ℕ × ℕ) × ℕ =>
      decide (p.1.1.unpair.2 < (domainList X p.1.1.unpair.1 p.2).length) &&
        ((domainList X p.1.1.unpair.1 p.2).getD p.1.1.unpair.2 0 == p.1.2)) :=
    Primrec.and.computableIn.comp
      (((PrimrecRel.decide Primrec.nat_lt).computableIn.comp
        (hj.pair (Primrec.list_length.computableIn.comp hl))).pair
        (Primrec.beq.computableIn.comp
          (((Primrec.list_getD 0).computableIn.comp (hl.pair hj)).pair
            (ComputableIn.snd.comp ComputableIn.fst))))
  have hp : ComputablePredIn {X.oracle} (fun p : (ℕ × ℕ) × ℕ =>
      p.1.1.unpair.2 < (domainList X p.1.1.unpair.1 p.2).length ∧
        (domainList X p.1.1.unpair.1 p.2).getD p.1.1.unpair.2 0 = p.1.2) :=
    ⟨_, hb, fun _ => by simp⟩
  exact hp.rePredIn_exists_nat

def tupleCoord (x j : ℕ) : ℕ := ((decode (α := List ℕ) x).getD []).getD j 0

theorem primrec_tupleCoord : Primrec₂ tupleCoord :=
  (Primrec.list_getD 0).comp
    (Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const [])) Primrec.snd

@[simp] theorem tupleCoord_encode (l : List ℕ) (j : ℕ) :
    tupleCoord (encode l) j = l.getD j 0 := by
  simp [tupleCoord]

theorem exists_domain_coordinate_indices (X : Set ℕ) :
    ∃ p : ℕ → ℕ → ℕ, Computable₂ p ∧ ∀ e j x,
      DomainEntry X (Nat.pair e j) x →
      tupleCoord x j ∈ Code.eval X.oracle (Code.ofNatCode (p e j)) (p e j) := by
  classical
  have hR := rePredIn_domainEntry X
  rw [Set.oracle_eq_indicator] at hR
  obtain ⟨s, hs, hd, hv⟩ := hR.exists_selector
  have hs' : Nat.RecursiveIn {X.oracle} s := by
    apply RecursiveIn.iff_nat.mp
    simpa only [Set.oracle_eq_indicator] using hs
  let F : ℕ →. ℕ := fun n => (s n).map (fun x => tupleCoord x n.unpair.2)
  have hproj : Nat.Primrec (fun n => tupleCoord n.unpair.2 n.unpair.1.unpair.2) :=
    Primrec.nat_iff.mp (primrec_tupleCoord.comp
      (Primrec.snd.comp Primrec.unpair)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
  have hF : Nat.RecursiveIn {X.oracle} F := by
    refine (((Nat.Primrec.id.recursiveIn).pair hs').map_primrec hproj).of_eq fun n => ?_
    simp [Seq.seq, F, Part.map_map, Function.comp_def]
  obtain ⟨c, hc⟩ := Code.exists_code.mp hF
  let p : ℕ → ℕ → ℕ := fun e j =>
    Code.encodeCode (Code.comp c (Nat.Partrec.Code.const (Nat.pair e j)).toSingleOracleCode)
  have hp : Primrec₂ p := by
    change Primrec (fun q : ℕ × ℕ =>
      Code.encodeCode (Code.comp c (Nat.Partrec.Code.const (Nat.pair q.1 q.2)).toSingleOracleCode))
    simpa only [Code.encodeCode_eq] using
      (Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const c)
        (Nat.Partrec.Code.primrec_toSingleOracleCode.comp
          (Nat.Partrec.Code.primrec_const.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)))))
  refine ⟨p, hp.to_comp.to₂, ?_⟩
  intro e j x hx
  have hdom : (s (Nat.pair e j)).Dom := (hd _).2 ⟨x, hx⟩
  have hval := hv (Nat.pair e j) _ (Part.get_mem hdom)
  have heq : (s (Nat.pair e j)).get hdom = x := hval.unique hx
  have hxS : x ∈ s (Nat.pair e j) := heq ▸ Part.get_mem hdom
  have hxF : tupleCoord x j ∈ F (Nat.pair e j) := by
    exact (Part.mem_map_iff _).mpr ⟨x, hxS, by simp⟩
  have heval : Code.eval X.oracle (Code.ofNatCode (p e j)) (p e j) = F (Nat.pair e j) := by
    simp [p, Code.ofNatCode_encodeCode, Code.eval_comp, Nat.Partrec.Code.eval_const, hc]
  exact heval.symm ▸ hxF

theorem exists_dnc_finite_avoidance {X : Set ℕ} {g : ℕ → ℕ}
    (hg : Computability.IsDNCRelativeTo X g) :
    ∃ h : ℕ → ℕ → ℕ, ComputableIn₂ {(cantorGraph g).oracle} h ∧
      ∀ e n, (OracleDomain X e).Finite → (OracleDomain X e).ncard ≤ n →
        h e n ∉ OracleDomain X e := by
  obtain ⟨p, hp, hpval⟩ := exists_domain_coordinate_indices X
  let h : ℕ → ℕ → ℕ := fun e n => encode ((List.range n).map (fun j => g (p e j)))
  have hs : ComputableIn₂ {(cantorGraph g).oracle} (fun e j => g (p e j)) :=
    (computableIn_cantorGraph_self g).comp hp.computableIn
  have hh : ComputableIn₂ {(cantorGraph g).oracle} h :=
    Primrec.encode.computableIn.comp (ComputableIn₂.list_range_map hs)
  refine ⟨h, hh, ?_⟩
  intro e n hfin hcard hx
  obtain ⟨j, hj, hentry⟩ := exists_domainEntry_lt hfin hcard hx
  have hv := hpval e j (h e n) hentry
  have hc : tupleCoord (h e n) j = g (p e j) := by
    simp [h, List.getD_eq_getElem?_getD, hj]
  exact hg (p e j) (hc ▸ hv)

theorem exists_dnc_family_avoidance {α : Type*} [Primcodable α]
    {X : Set ℕ} {g : ℕ → ℕ} (hg : Computability.IsDNCRelativeTo X g)
    {R : α × ℕ → Prop} (hR : REPredIn {X.oracle} R)
    (b : α → ℕ) (hb : Computable b) :
    ∃ a : α → ℕ, ComputableIn {(cantorGraph g).oracle} a ∧
      ∀ u, {j | R (u, j)}.Finite → {j | R (u, j)}.ncard ≤ b u → ¬ R (u, a u) := by
  obtain ⟨h, hh, havoid⟩ := exists_dnc_finite_avoidance hg
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hR
  let e : α → ℕ := fun u => encode (Code.curry c (encode u))
  have he : Computable e :=
    (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode)).to_comp
  have heq (u : α) : OracleDomain X (e u) = {j | R (u, j)} := by
    ext j
    simp only [OracleDomain, Set.mem_ofPred_eq]
    rw [show Code.ofNatCode (e u) = Code.curry c (encode u) by
      simpa only [e, Code.encodeCode_eq] using Code.ofNatCode_encodeCode (Code.curry c (encode u)),
      Code.eval_curry]
    exact (hc (u, j)).symm
  refine ⟨fun u => h (e u) (b u), hh.comp (he.computableIn.pair hb.computableIn), ?_⟩
  intro u hfin hcard
  have ha := havoid (e u) (b u) (heq u ▸ hfin) (heq u ▸ hcard)
  simpa only [heq, Set.mem_ofPred_eq] using ha

end BoundedHindman.Separation
