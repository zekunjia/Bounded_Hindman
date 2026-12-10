/-
The lemmas `comp_list_map`, `comp_cond`, `comp_find_nat`, and `rec_find_nat` are
adapted from private helpers in the following PaperLib modules, respectively:
- PaperLib/Logic/ReverseMathematics/TuringIdeal.lean
- PaperLib/Computability/Simple/Cohesive.lean
- PaperLib/Computability/TuringDegree/EffectiveHindman.lean
- PaperLib/Computability/TuringDegree/SingleOracle/Enumeration.lean

The sources are from google-deepmind/formal-papers, revision
91adefe6461210c45db016e24d90cbff62062886, licensed under Apache-2.0.
The local adaptations rename and export the helpers, adjust proof terms, and
generalize `comp_list_map` to lists over an inhabited primcodable type.
See dependencies/ATTRIBUTION.md for the original lemma names and
dependencies/licenses/Apache-2.0.txt for the license.
-/

module

public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import PaperLib.Logic.ReverseMathematics.TuringIdeal
public import TauCeti.Computability.Hierarchy.One

@[expose] public section

namespace BoundedHindman.Separation

open PaperLib.Computability

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
  {O : Set (ℕ →. ℕ)}

theorem comp_list_map [Inhabited β] {f : α → List β} {g : α → β → γ}
    (hf : ComputableIn O f) (hg : ComputableIn₂ O g) :
    ComputableIn O (fun a => (f a).map (g a)) := by
  have hs : ComputableIn₂ O (fun a i => g a ((f a).getD i default)) :=
    hg.comp (ComputableIn.fst.pair ((Primrec.list_getD default).computableIn.comp
      ((hf.comp ComputableIn.fst).pair ComputableIn.snd)))
  refine ((ComputableIn₂.list_range_map hs).comp
    (ComputableIn.id.pair (Primrec.list_length.computableIn.comp hf))).of_eq fun a => ?_
  refine congrArg Part.some (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp [List.getD_eq_getElem?_getD, show i < (f a).length by simpa using h₂]

theorem comp_cond {b : α → Bool} {f g : α → β}
    (hb : ComputableIn O b) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => cond (b a) (f a) (g a)) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hb.pair (hf.pair hg))

theorem comp_list_any [Inhabited β] {f : α → List β} {b : α → β → Bool}
    (hf : ComputableIn O f) (hb : ComputableIn₂ O b) :
    ComputableIn O (fun a => (f a).any (b a)) := by
  have hm := comp_list_map hf hb
  refine ((Primrec.list_any Primrec.id Primrec.snd.to₂).computableIn.comp hm).of_eq fun a => ?_
  simp [Function.comp_def]

theorem comp_list_filter [Inhabited β] {f : α → List β} {b : α → β → Bool}
    (hf : ComputableIn O f) (hb : ComputableIn₂ O b) :
    ComputableIn O (fun a => (f a).filter (b a)) := by
  let step : α → β → List β := fun a x => cond (b a x) [x] []
  have hs : ComputableIn₂ O step :=
    comp_cond hb (Primrec.list_cons.computableIn.comp
      (ComputableIn.snd.pair (ComputableIn.const []))) (ComputableIn.const [])
  refine (Primrec.list_flatten.computableIn.comp (comp_list_map hf hs)).of_eq fun a => ?_
  congr 1
  change ((f a).map (step a)).flatten = (f a).filter (b a)
  induction f a with
  | nil => rfl
  | cons x xs ih =>
    cases hbx : b a x <;> simpa [step, hbx] using ih

theorem exists_computableIn_choice {X : ℕ → ℕ} {R : α × β → Prop}
    (hR : REPredIn {(X : ℕ →. ℕ)} R) (h : ∀ a, ∃ b, R (a, b)) :
    ∃ f : α → β, ComputableIn {(X : ℕ →. ℕ)} f ∧ ∀ a, R (a, f a) := by
  classical
  obtain ⟨s, hs, hd, hv⟩ := hR.exists_selector
  have hdom (a : α) : (s a).Dom := (hd a).2 (h a)
  exact ⟨fun a => (s a).get (hdom a), hs.of_eq_tot (fun a => Part.get_mem _),
    fun a => hv a _ (Part.get_mem _)⟩

theorem comp_find_nat {P : ℕ → ℕ → Bool}
    (hP : ComputableIn₂ O P) (hex : ∀ a, ∃ n, P a n = true) :
    ComputableIn O (fun a => @Nat.find (fun n => P a n = true) inferInstance (hex a)) := by
  let g : ℕ → ℕ := fun q => cond (P q.unpair.1 q.unpair.2) 0 1
  have hg : ComputableIn O g :=
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (hP.comp Primrec.unpair.computableIn)
  have hr := (RecursiveIn.iff_nat.mp hg).rfind
  refine RecursiveIn.iff_nat.mpr (hr.of_eq_tot fun a => ?_)
  let fpred : ℕ →. Bool := fun n => (fun m => decide (m = 0)) <$> Part.some (g (Nat.pair a n))
  change Nat.find (hex a) ∈ Nat.rfind fpred
  rw [Nat.mem_rfind]
  refine ⟨?_, fun {m} hm => ?_⟩
  · have hk := @Nat.find_spec (fun n => P a n = true) _ (hex a)
    simp [fpred, g, hk]
  · have hm' : P a m = false :=
      Bool.eq_false_iff.mpr (@Nat.find_min (fun n => P a n = true) _ (hex a) m hm)
    simp [fpred, g, hm']

theorem rec_find_nat {b : α × ℕ → Bool} (hb : ComputableIn O b) :
    RecursiveIn O (fun a => Nat.rfind fun n => Part.some (b (a, n))) := by
  have hn := Primrec.not.computableIn.comp hb
  refine (Nat.RecursiveIn.rfind hn).of_eq fun n => ?_
  cases he : Encodable.decode (α := α) n with
  | none =>
    simpa [he, Encodable.decode_prod_val] using
      Nat.rfind_zero_none (fun _ => Part.none) rfl
  | some a =>
    simp only [Encodable.decode_prod_val, Nat.unpair_pair, Encodable.decode_nat,
      Option.map_some, he, Option.bind_some, Part.map_some, Part.map_eq_map,
      Part.coe_some, Part.bind_some]
    congr 1
    funext k
    cases b (a, k) <;> rfl

theorem rec_iterate_nat {step : ℕ →. ℕ} (hs : Nat.RecursiveIn O step) (a : ℕ) :
    Nat.RecursiveIn O (fun n => Nat.rec (Part.some a)
      (fun _ prev => prev.bind step) n) := by
  have hp : Nat.Primrec (fun n => n.unpair.2.unpair.2) :=
    Primrec.nat_iff.mp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp Primrec.unpair)))
  have hn : Nat.Primrec (fun n => Nat.pair 0 n) :=
    Primrec.nat_iff.mp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)
  refine ((Nat.RecursiveIn.prec ((Nat.Primrec.const a).recursiveIn)
    (hs.comp_primrec hp)).comp_primrec hn).of_eq fun n => ?_
  simp only [Nat.unpair_pair, Part.coe_some, Part.bind_eq_bind]

theorem comp_of_recursive_orbit {step : ℕ →. ℕ} (hs : Nat.RecursiveIn O step)
    {a : ℕ → ℕ} (ha : ∀ n, a (n + 1) ∈ step (a n)) : ComputableIn O a := by
  refine RecursiveIn.iff_nat.mpr ((rec_iterate_nat hs (a 0)).of_eq_tot fun n => ?_)
  induction n with
  | zero => exact Part.mem_some _
  | succ n ih => exact Part.mem_bind ih (ha n)

theorem compPred_jump_of_rePred {X : Set ℕ} {p : α → Prop}
    (hp : REPredIn {X.oracle} p) : ComputablePredIn {X.jump.oracle} p := by
  have hσ := rePredIn_singleton_oracle_iff_isSigma_one.mp hp
  obtain ⟨f, hf, _, he⟩ := hσ.oneOneReducible_jump
  exact ((computablePredIn_mem_self X.jump).preimage hf.computableIn).of_eq
    (fun a => (he a).symm)

open scoped Computability

theorem exists_strictMono_computableIn_subset {H X : Set ℕ} (hH : H.Infinite)
    (hred : H.oracle ≤ᵀ X.oracle) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ComputableIn {X.oracle} a ∧
      (∀ n, 0 < a n) ∧ Set.range a ⊆ H := by
  classical
  let P : ℕ → ℕ → Bool := fun b m => decide (b < m) && decide (H.indicator 1 m = 1)
  have hP : ComputableIn₂ {H.oracle} P :=
    Primrec.and.computableIn.comp
      ((PrimrecRel.decide Primrec.nat_lt).computableIn.pair
        ((PrimrecRel.decide Primrec.eq).computableIn.comp
          ((H.computableIn_indicator.comp ComputableIn.snd).pair (ComputableIn.const 1))))
  have he : ∀ b, ∃ m, P b m = true := by
    intro b
    obtain ⟨m, hm, hbm⟩ := hH.exists_gt b
    exact ⟨m, by simp [P, hbm, Set.indicator_of_mem hm]⟩
  let next : ℕ → ℕ := fun b => @Nat.find (fun m => P b m = true) inferInstance (he b)
  have hc : ComputableIn {H.oracle} next := comp_find_nat hP he
  have hs (b : ℕ) : b < next b ∧ next b ∈ H := by
    have hp : P b (next b) = true := Nat.find_spec (he b)
    simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨hp.1, ?_⟩
    by_contra hn
    have hz : H.indicator 1 (next b) = 0 := Set.indicator_of_notMem hn 1
    omega
  let a : ℕ → ℕ := fun n => Nat.rec (next 0) (fun _ x => next x) n
  have hstep : ComputableIn₂ {H.oracle} (fun (_ : ℕ) (q : ℕ × ℕ) => next q.2) :=
    hc.comp (ComputableIn.snd.comp ComputableIn.snd)
  have ha : ComputableIn {H.oracle} a :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (next 0)) hstep
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun n => (hs (a n)).1
  refine ⟨a, hm, ha.subst (fun _ hu => Set.mem_singleton_iff.mp hu ▸ hred),
    fun n => lt_of_lt_of_le (hs 0).1 (hm.monotone (Nat.zero_le n)), ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact (hs 0).2
  | succ n => exact (hs (a n)).2

end BoundedHindman.Separation
