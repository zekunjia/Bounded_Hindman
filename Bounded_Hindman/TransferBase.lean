import Bounded_Hindman.ReturnTest
import Bounded_Hindman.VisitCount
import Bounded_Hindman.CofinalTrees

namespace BoundedHindman.VisitCount
open ExpArith ReindexAction
variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def Positive (G : M → Prop) : Prop :=
  ∃ K : M, ∀ B : M, ∃ N : M, B < N ∧ N ≤ K * count G N

def Hit (h : ModelsACA0 M S) (u : M) (p q : CodedWord M S 3) (l t : M) : Prop :=
  ∃ i k : M, i ≤ l ∧ i + k = t ∧ NodeAgrees 2 u (oneSidedShift.act h i p) ∧
    NodeAgrees 2 u (oneSidedShift.act h k q)

theorem arith_hit_orbit (h : ModelsACA0 M S) (u : M) (p q : CodedWord M S 3)
    {n : ℕ} {a l t : (Fin n → M) → M}
    (ha : ArithFunction S a) (hl : ArithFunction S l) (ht : ArithFunction S t) :
    ArithDefinable S (fun v ↦ Hit h u (oneSidedShift.act h (a v) p) q (l v) (t v)) := by
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  let ρ : Fin n → Fin (n+1+1) := fun k ↦ k.castSucc.castSucc
  have hi := ArithFunction.var (S := S) (M := M) i
  have hj := ArithFunction.var (S := S) (M := M) j
  have hp := (oneSidedShift.orbitFamily h p).nodeAgrees_arith h.1.1.1
    (K := 2) (.const u) (hi.add (ha.reindex ρ))
  have hq := (oneSidedShift.orbitFamily h q).nodeAgrees_arith h.1.1.1 (K := 2) (.const u) hj
  refine ((hi.le (hl.reindex ρ)).and (((hi.add hj).eq (ht.reindex ρ)).and
    (hp.and hq))).ex.ex.congr fun v ↦ ?_
  simp only [Hit, i, j, ρ, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_def,
    orbitFamily, act_add]

theorem arith_hit (h : ModelsACA0 M S) (u : M) (p q : CodedWord M S 3) (l : M) :
    ArithDefinable S (fun v : Fin 1 → M ↦ Hit h u p q l (v 0)) := by
  simpa only [act_zero] using
    (arith_hit_orbit h u p q (.const 0) (.const l) (.var (0 : Fin 1)))


end BoundedHindman.VisitCount
