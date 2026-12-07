import Bounded_Hindman.ArithmeticClosure
import Bounded_Hindman.TernaryReductionCore

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def bitSet (c : M → Bool) : Set M := {x | c x = true}

def arraySet (f : M → M → Bool) : Set M :=
  {p | f (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p) = true}

theorem pair_mem_arraySet_iff (hI0 : ModelsISigma 0 M S)
    (f : M → M → Bool) (a b : M) :
    ExpArith.mPair a b ∈ arraySet f ↔ f a b = true := by
  simp only [arraySet, Set.mem_ofPred_eq,
    ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]

def ModelsHTTwo (M : Type*) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ c : M → Bool, bitSet c ∈ S →
    ∃ H ∈ S, Unbounded H ∧ ∃ e : Bool, Homogeneous c H e

def ModelsDTwo (M : Type*) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ f : M → M → Bool, arraySet f ∈ S → Stable f →
    ∃ G ∈ S, Unbounded G ∧
      ∃ e : Bool, ∀ a ∈ G, ∃ t : M, ∀ s : M, t ≤ s → f a s = e

theorem phase_part_mem (hRCA : ModelsRCA0 M S)
    (H : Set M) (hH : H ∈ S) (phase : M → Bool)
    (hp : bitSet phase ∈ S) (d : Bool) :
    {x | x ∈ H ∧ phase x = d} ∈ S := by
  cases d with
  | false =>
    have h := ModelsDelta1CA.inter_mem hRCA.1.2 hH
      (ModelsDelta1CA.compl_mem hRCA.1.2 hp)
    convert h using 1
    ext x
    cases hx : phase x <;> simp [bitSet, hx]
  | true =>
    exact ModelsDelta1CA.inter_mem hRCA.1.2 hH hp

theorem coded_function_tail_mem (hRCA : ModelsRCA0 M S)
    (H : Set M) (hH : H ∈ S) (g : M → M)
    (hg : IsCodedFun M S g) (hgle : ∀ x, g x ≤ x) (b : M) :
    {x | x ∈ H ∧ b < g x} ∈ S := by
  let φ : L2Formula 2 2 := .and (.mem 0 (.var 1))
    (.bdExLe (.var 1) (.and
      (ExpArith.mPairMemFormula 1 (.var 1) (.var 2))
      (.lt (.var 0) (.var 2))))
  have hφ : φ.IsSigma0 := .and (.mem _ _)
    (.bdExLe _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.lt _ _)))
  have hP : ∀ j : Fin 2, (![H, codedGraph g] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hH
    · exact hg
  have hev (x : M) :
      φ.Holds (Fin.snoc ![b] x) ![H, codedGraph g] ↔ x ∈ H ∧ b < g x := by
    simp only [φ, L2Formula.holds_and, L2Formula.holds_mem,
      L2Formula.holds_bdExLe, L2Formula.holds_lt,
      ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var]
    change (x ∈ H ∧ ∃ y ≤ x, ExpArith.mPair x y ∈ codedGraph g ∧ b < y) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1]
    constructor
    · rintro ⟨hx, y, _, hy, hby⟩
      exact ⟨hx, hy ▸ hby⟩
    · rintro ⟨hx, hbx⟩
      exact ⟨hx, g x, hgle x, rfl, hbx⟩
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 φ hφ ![b] ![H, codedGraph g] hP
  convert hc using 1
  ext x
  exact (hev x).symm

theorem reduction_color_mem (hRCA : ModelsRCA0 M S)
    (A : TernaryReductionData M) (f : M → M → Bool)
    (hf : arraySet f ∈ S)
    (hlo : IsCodedFun M S A.lo) (hhi : IsCodedFun M S A.hi)
    (hp : bitSet A.phase ∈ S)
    (hlo_le : ∀ x, A.lo x ≤ x) (hhi_le : ∀ x, A.hi x ≤ x) :
    bitSet (color A f) ∈ S := by
  let p : L2Formula 3 4 := ExpArith.mPairMemFormula 0 (.var 1) (.var 2)
  let q : L2Formula 3 4 := .mem 3 (.var 0)
  let φ : L2Formula 1 4 := .bdExLe (.var 0) (.bdExLe (.var 0)
    (.and (ExpArith.mPairMemFormula 1 (.var 0) (.var 1))
      (.and (ExpArith.mPairMemFormula 2 (.var 0) (.var 2))
        (.or (.and p q.not) (.and p.not q)))))
  have hφ : φ.IsSigma0 := .bdExLe _ (.bdExLe _
    (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
      (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
        (.or (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.not (.mem _ _)))
          (.and (.not (ExpArith.isSigma0_mPairMemFormula _ _ _)) (.mem _ _))))))
  let P : Fin 4 → Set M := ![arraySet f, codedGraph A.lo, codedGraph A.hi, bitSet A.phase]
  have hP : ∀ j, P j ∈ S := by
    intro j
    fin_cases j
    · exact hf
    · exact hlo
    · exact hhi
    · exact hp
  have hev (x : M) : φ.Holds (Fin.snoc Fin.elim0 x) P ↔ color A f x = true := by
    simp only [φ, p, q, L2Formula.holds_bdExLe, L2Formula.holds_and,
      L2Formula.holds_or, L2Formula.holds_not, L2Formula.holds_mem,
      ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var]
    change (∃ a ≤ x, ∃ b ≤ x,
      ExpArith.mPair x a ∈ codedGraph A.lo ∧
      ExpArith.mPair x b ∈ codedGraph A.hi ∧
      ((ExpArith.mPair a b ∈ arraySet f ∧ ¬ x ∈ bitSet A.phase) ∨
       (¬ ExpArith.mPair a b ∈ arraySet f ∧ x ∈ bitSet A.phase))) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1,
      pair_mem_arraySet_iff hRCA.1.1, bitSet, Set.mem_ofPred_eq]
    have hxor (u v : Bool) :
        ((u = true ∧ ¬ v = true) ∨ (¬ u = true ∧ v = true)) ↔
          Bool.xor u v = true := by
      cases u <;> cases v <;> decide
    constructor
    · rintro ⟨a, _, b, _, ha, hb, h⟩
      subst a
      subst b
      exact (hxor _ _).mp h
    · intro h
      exact ⟨A.lo x, hlo_le x, A.hi x, hhi_le x, rfl, rfl, (hxor _ _).mpr h⟩
  have hc := ModelsDelta1CA.mem_of_isSigma0 hRCA.1.2 φ hφ Fin.elim0 P hP
  convert hc using 1
  ext x
  exact (hev x).symm

end BoundedHindman
