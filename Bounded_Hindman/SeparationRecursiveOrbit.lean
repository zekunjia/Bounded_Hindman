import Bounded_Hindman.SeparationComputability

namespace BoundedHindman.Separation

open PaperLib.Computability Encodable

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
  {O : Set (ℕ →. ℕ)}

theorem recursive_with_input {f : α →. β} (hf : RecursiveIn O f) :
    RecursiveIn O (fun a => (f a).map (fun b => (a, b))) := by
  have hi : ComputableIn O (@id α) := ComputableIn.id
  refine (Nat.RecursiveIn.pair hi hf).of_eq fun n => ?_
  cases decode (α := α) n with
  | none => simp [Seq.seq]
  | some a => simp [Seq.seq, Part.map_map, Function.comp_def]

theorem recursive_map_with_input {f : α →. β} {k : α → β → γ}
    (hf : RecursiveIn O f) (hk : ComputableIn₂ O k) :
    RecursiveIn O (fun a => (f a).map (k a)) := by
  refine (RecursiveIn.bind (recursive_with_input hf) hk).of_eq fun a => ?_
  simp [Part.bind_some_eq_map, Part.map_map, Function.comp_def]

theorem comp_of_recursive_state_orbit [Inhabited α] {step : α →. α}
    (hs : RecursiveIn O step) {a : ℕ → α}
    (ha : ∀ n, a (n + 1) ∈ step (a n)) : ComputableIn O a := by
  have he : ComputableIn O (fun n => encode (a n)) :=
    comp_of_recursive_orbit hs (fun n => by
      change encode (a (n + 1)) ∈ Part.bind (decode (α := α) (encode (a n)) : Part α)
        (fun x => (step x).map encode)
      simpa only [encodek, Part.coe_some, Part.bind_some] using Part.mem_map encode (ha n))
  have hd : Primrec (fun n : ℕ => (decode (α := α) n).getD default) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  exact (hd.computableIn.comp he).of_eq (fun n => by simp)

end BoundedHindman.Separation
