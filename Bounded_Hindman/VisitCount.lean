import Bounded_Hindman.ArithRecursion

/-! Internal counting for arithmetically definable orbit tests.
The counter is the last entry of a finite arithmetic trace, not an external
cardinality of an initial segment (which need not be externally finite). -/

namespace BoundedHindman.VisitCount

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable {P Q : M → Prop}

private noncomputable def step (P : M → Prop) (i a : M) : M := by
  classical
  exact if P i then a + 1 else a

/-- Count hits of P in the internal interval [0,N). -/
noncomputable def count (P : M → Prop) (N : M) : M := by
  classical
  exact if h : ∃ t : M × M, ArithRecTrace (step P) 0 t.1 t.2 N then
    seqAt h.choose.1 h.choose.2 N else 0

private theorem trace_exists (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) (N : M) :
    ∃ K c : M, ArithRecTrace (step P) 0 K c N := by
  classical
  have hs : ArithFunction S (fun v : Fin 2 → M ↦ step P (v 0) (v 1)) := by
    have hp : ArithDefinable S (fun v : Fin 2 → M ↦ P (v 0)) := hP.reindex ![0]
    exact ArithFunction.ite hp ((ArithFunction.var 1).add (.const 1)) (.var 1)
  obtain ⟨K, c, _, h0, hsucc⟩ :=
    hACA.1.exists_primRec_trace (step P) (hs.isCodedFun₂ hACA) 0 N
  exact ⟨K, c, h0, hsucc⟩

private theorem count_trace (hACA : ModelsACA0 M S) {K c N : M}
    (h : ArithRecTrace (step P) 0 K c N) :
    count P N = seqAt K c N := by
  have e : ∃ t : M × M, ArithRecTrace (step P) 0 t.1 t.2 N := ⟨(K, c), h⟩
  rw [count, dite_eq_left e]
  exact arithRecTrace_unique hACA (step P) e.choose_spec h N le_rfl

theorem count_zero (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) :
    count P 0 = 0 := by
  obtain ⟨_, _, h⟩ := trace_exists hACA hP 0
  exact (count_trace hACA h).trans h.1

theorem count_succ (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) (N : M) [Decidable (P N)] :
    count P (N + 1) = if P N then count P N + 1 else count P N := by
  obtain ⟨_, _, h⟩ := trace_exists hACA hP (N + 1)
  rw [count_trace hACA h, count_trace hACA (h.restrict (ExpArith.lt_add_one N).le),
    h.2 N (ExpArith.lt_add_one N)]
  by_cases hp : P N <;> simp [step, hp]

private theorem arith_trace (hACA : ModelsACA0 M S)
    {n : ℕ} {R : (Fin n → M) → M → Prop} {N K c : (Fin n → M) → M}
    (hR : ArithDefinable S (fun v : Fin (n+1) → M ↦ R (Fin.init v) (v (Fin.last n))))
    (hN : ArithFunction S N) (hK : ArithFunction S K) (hc : ArithFunction S c) :
    ArithDefinable S (fun v ↦ ArithRecTrace (step (R v)) 0 (K v) (c v) (N v)) := by
  classical
  have hi : ArithFunction S (fun v : Fin (n+1) → M ↦ v (Fin.last n)) := .var _
  have hK' : ArithFunction S (fun v : Fin (n+1) → M ↦ K (Fin.init v)) := hK.reindex Fin.castSucc
  have hc' : ArithFunction S (fun v : Fin (n+1) → M ↦ c (Fin.init v)) := hc.reindex Fin.castSucc
  have hN' : ArithFunction S (fun v : Fin (n+1) → M ↦ N (Fin.init v)) := hN.reindex Fin.castSucc
  have hzero := (ArithFunction.seqAt hACA.1.1.1 hK hc (.const 0)).eq (.const 0)
  have hprev := ArithFunction.seqAt hACA.1.1.1 hK' hc' hi
  have hnext := ArithFunction.seqAt hACA.1.1.1 hK' hc' (hi.add (.const 1))
  have heq := hnext.eq (ArithFunction.ite hR (hprev.add (.const 1)) hprev)
  exact (hzero.and ((hi.lt hN').imp heq).all).congr (fun v ↦ by
    simp only [ArithRecTrace, step, Fin.snoc_last, Fin.init_snoc])

private theorem lift_pred {n : ℕ} {R : (Fin n → M) → M → Prop}
    (hR : ArithDefinable S (fun v : Fin (n+1) → M ↦ R (Fin.init v) (v (Fin.last n)))) :
    ArithDefinable S (fun v : Fin (n+1+1) → M ↦
      R (Fin.init (Fin.init v)) (v (Fin.last (n+1)))) := by
  let ρ : Fin (n+1) → Fin (n+1+1) :=
    Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n+1))
  exact (hR.reindex ρ).congr (fun v ↦ by
    have he : Fin.init (v ∘ ρ) = Fin.init (Fin.init v) := by
      funext i
      simp only [Fin.init, Function.comp_apply, ρ, Fin.snoc_castSucc]
    simp only [he, Function.comp_apply, ρ, Fin.snoc_last])

theorem arith_count (hACA : ModelsACA0 M S)
    {n : ℕ} {P : (Fin n → M) → M → Prop} {N : (Fin n → M) → M}
    (hP : ArithDefinable S (fun v : Fin (n+1) → M ↦ P (Fin.init v) (v (Fin.last n))))
    (hN : ArithFunction S N) :
    ArithFunction S (fun v ↦ count (P v) (N v)) := by
  have hN' : ArithFunction S (fun v : Fin (n+1+1+1) → M ↦
      N (Fin.init (Fin.init (Fin.init v)))) :=
    hN.reindex (fun i ↦ i.castSucc.castSucc.castSucc)
  have hK := ArithFunction.var (S := S) (M := M) (Fin.last (n+1)).castSucc
  have hc := ArithFunction.var (S := S) (M := M) (Fin.last (n+1+1))
  have ht := arith_trace hACA (R := fun v ↦ P (Fin.init (Fin.init (Fin.init v))))
    (lift_pred (R := fun v ↦ P (Fin.init (Fin.init v)))
      (lift_pred (R := fun v ↦ P (Fin.init v)) (lift_pred hP))) hN' hK hc
  have he := (ArithFunction.seqAt hACA.1.1.1 hK hc hN').eq
    (.var (Fin.last n).castSucc.castSucc)
  refine (ht.and he).ex.ex.congr fun v ↦ ?_
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  change (∃ K c, ArithRecTrace (step (P (Fin.init v))) 0 K c (N (Fin.init v)) ∧
      seqAt K c (N (Fin.init v)) = v (Fin.last n)) ↔ _
  constructor
  · rintro ⟨K, c, h, eq⟩
    exact (count_trace hACA h).trans eq
  · intro eq
    have hp : ArithDefinable S (fun w : Fin 1 → M ↦ P (Fin.init v) (w 0)) :=
      (hP.specialize (Fin.init v)).congr (fun w ↦ by
        rw [Fin.append_right_eq_snoc, Fin.init_snoc, Fin.snoc_last])
    obtain ⟨K, c, h⟩ := trace_exists hACA hp (N (Fin.init v))
    exact ⟨K, c, h, (count_trace hACA h).symm.trans eq⟩

theorem arith_count_fixed (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)))
    {n : ℕ} {N : (Fin n → M) → M} (hN : ArithFunction S N) :
    ArithFunction S (fun v ↦ count P (N v)) :=
  arith_count hACA (P := fun _ ↦ P) (hP.reindex ![Fin.last n]) hN

private theorem ind {A : M → Prop} (hACA : ModelsACA0 M S)
    (hA : ArithDefinable S (fun v : Fin 1 → M ↦ A (v 0)))
    (hz : A 0) (hs : ∀ i, A i → A (i + 1)) : ∀ i, A i :=
  hA.induction hACA hz hs

private theorem ind_le {A : M → Prop} (hACA : ModelsACA0 M S) (N : M)
    (hA : ArithDefinable S (fun v : Fin 1 → M ↦ A (v 0)))
    (hz : A 0) (hs : ∀ i < N, A i → A (i + 1)) : A N := by
  have hx : ∀ i, i ≤ N → A i := by
    refine ind hACA (((ArithFunction.var 0).le (.const N)).imp hA) (fun _ ↦ hz) ?_
    intro i ih hi
    have hlt : i < N := ExpArith.add_one_le_iff.mp hi
    exact hs i hlt (ih hlt.le)
  exact hx N le_rfl

theorem count_le (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) (N : M) :
    count P N ≤ N := by
  classical
  refine ind_le hACA N (A := fun i ↦ count P i ≤ i)
    ((arith_count_fixed hACA hP (.var 0)).le (.var 0)) ?_ ?_
  · exact (count_zero hACA hP).le
  intro i _ ih
  rw [count_succ hACA hP]
  split
  · exact add_le_add ih le_rfl
  · exact ih.trans le_self_add

theorem mono (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)))
    (hQ : ArithDefinable S (fun v : Fin 1 → M ↦ Q (v 0))) (N : M)
    (h : ∀ i < N, P i → Q i) :
    count P N ≤ count Q N := by
  classical
  refine ind_le hACA N (A := fun i ↦ count P i ≤ count Q i)
    ((arith_count_fixed hACA hP (.var 0)).le (arith_count_fixed hACA hQ (.var 0))) ?_ ?_
  · rw [count_zero hACA hP, count_zero hACA hQ]
  intro i hi ih
  rw [count_succ hACA hP, count_succ hACA hQ]
  by_cases hp : P i
  · simpa only [ite_eq_left hp, ite_eq_left (h i hi hp)] using add_le_add ih (le_refl (1 : M))
  · rw [ite_eq_right hp]
    split
    · exact ih.trans le_self_add
    · exact ih

theorem union_le (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)))
    (hQ : ArithDefinable S (fun v : Fin 1 → M ↦ Q (v 0))) (N : M) :
    count (fun i ↦ P i ∨ Q i) N ≤ count P N + count Q N := by
  classical
  have hU : ArithDefinable S (fun v : Fin 1 → M ↦ (fun i ↦ P i ∨ Q i) (v 0)) := hP.or hQ
  refine ind_le hACA N (A := fun i ↦ count (fun t ↦ P t ∨ Q t) i ≤ count P i + count Q i)
    ((arith_count_fixed hACA (P := fun t ↦ P t ∨ Q t) hU (.var 0)).le
      ((arith_count_fixed hACA hP (.var 0)).add (arith_count_fixed hACA hQ (.var 0)))) ?_ ?_
  · rw [count_zero hACA (P := fun t ↦ P t ∨ Q t) hU]
    exact zero_le
  intro i _ ih
  rw [count_succ hACA (P := fun t ↦ P t ∨ Q t) hU, count_succ hACA hP, count_succ hACA hQ]
  by_cases hp : P i
  · rw [ite_eq_left (Or.inl hp), ite_eq_left hp, add_right_comm]
    exact add_le_add (ih.trans (add_le_add le_rfl (by split; exact le_self_add; exact le_rfl))) le_rfl
  · by_cases hq : Q i
    · rw [ite_eq_left (Or.inr hq), ite_eq_right hp, ite_eq_left hq, ← add_assoc]
      exact add_le_add ih le_rfl
    · simpa only [hp, hq, or_self, ite_false] using ih

theorem union_eq (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)))
    (hQ : ArithDefinable S (fun v : Fin 1 → M ↦ Q (v 0))) (N : M)
    (h : ∀ i < N, P i → ¬ Q i) :
    count (fun i ↦ P i ∨ Q i) N = count P N + count Q N := by
  classical
  refine ind_le hACA N (A := fun i ↦ count (fun t ↦ P t ∨ Q t) i = count P i + count Q i)
    ((arith_count_fixed hACA (P := fun t ↦ P t ∨ Q t) (hP.or hQ) (.var 0)).eq
      ((arith_count_fixed hACA hP (.var 0)).add (arith_count_fixed hACA hQ (.var 0)))) ?_ ?_
  · rw [count_zero hACA (P := fun t ↦ P t ∨ Q t) (hP.or hQ),
      count_zero hACA hP, count_zero hACA hQ, add_zero]
  intro i hi ih
  rw [count_succ hACA (P := fun t ↦ P t ∨ Q t) (hP.or hQ),
    count_succ hACA hP, count_succ hACA hQ, ih]
  by_cases hp : P i
  · rw [ite_eq_left (Or.inl hp), ite_eq_left hp, ite_eq_right (h i hi hp), add_right_comm]
  · by_cases hq : Q i
    · rw [ite_eq_left (Or.inr hq), ite_eq_right hp, ite_eq_left hq, add_assoc]
    · simp [hp, hq]

theorem arith_shift (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)))
    (h : M) : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0 + h)) :=
  hP.comp ![(fun v : Fin 1 → M ↦ v 0 + h)] (fun i ↦ by
    fin_cases i
    exact (ArithFunction.var 0).add (.const h))

theorem count_add (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) (N h : M) :
    count P (N+h) = count P h + count (fun i ↦ P (i+h)) N := by
  classical
  have hPh := arith_shift hP h
  refine ind_le hACA N (A := fun i ↦ count P (i+h) = count P h + count (fun t ↦ P (t+h)) i)
    ((arith_count_fixed hACA hP ((ArithFunction.var 0).add (.const h))).eq
      ((ArithFunction.const (count P h)).add
        (arith_count_fixed hACA (P := fun t ↦ P (t+h)) hPh (.var 0)))) ?_ ?_
  · rw [zero_add, count_zero hACA (P := fun t ↦ P (t+h)) hPh, add_zero]
  intro i _ ih
  rw [add_right_comm i 1 h, count_succ hACA hP,
    count_succ hACA (P := fun t ↦ P (t+h)) hPh, ih]
  by_cases hp : P (i+h) <;> simp [hp, add_assoc]

theorem length_mono (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) :
    Monotone (count P) := by
  intro a b hab
  obtain ⟨h, rfl⟩ := exists_add_of_le hab
  rw [add_comm a h, count_add hACA hP]
  exact le_self_add

theorem shift_le (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) (N h : M) :
    count (fun i ↦ P (i+h)) N ≤ count P N + h := by
  calc
    _ ≤ count P (N+h) := by rw [count_add hACA hP]; exact le_add_self
    _ = count P N + count (fun i ↦ P (i+N)) h := by
      rw [add_comm N h, count_add hACA hP]
    _ ≤ _ := add_le_add le_rfl
      (count_le hACA (P := fun t ↦ P (t+N)) (arith_shift hP N) h)

theorem syndetic (hACA : ModelsACA0 M S)
    (hP : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0))) (N R : M)
    (h : ∀ i, ∃ j ≤ R, P (i+j)) :
    N ≤ (R+1) * (count P N + 1) := by
  classical
  have hm := length_mono hACA hP
  have block (i : M) : count P i + 1 ≤ count P (i + (R+1)) := by
    obtain ⟨j, hj, ht⟩ := h i
    calc
      _ ≤ count P (i+j) + 1 := add_le_add (hm le_self_add) le_rfl
      _ = count P (i+j+1) := by rw [count_succ hACA hP, ite_eq_left ht]
      _ ≤ _ := hm (by rw [add_assoc]; exact add_le_add le_rfl (add_le_add hj le_rfl))
  have hblocks : ∀ k, k ≤ count P ((R+1)*k) := by
    refine ind hACA ((ArithFunction.var 0).le
      (arith_count_fixed hACA hP ((ArithFunction.const (R+1)).mul (.var 0)))) zero_le ?_
    intro k ih
    rw [mul_add, mul_one]
    exact (add_le_add ih le_rfl).trans (block _)
  by_contra hnot
  exact (not_le_of_gt (ExpArith.lt_add_one (count P N)))
    ((hblocks _).trans (hm (lt_of_not_ge hnot).le))

private theorem split_count (h : ModelsACA0 M S)
    (ha : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)))
    (hb : ArithDefinable S (fun v : Fin 1 → M ↦ Q (v 0))) (N : M) :
    count (fun i ↦ P i ∨ Q i) N = count P N + count (fun i ↦ Q i ∧ ¬ P i) N := by
  have e : (fun i ↦ P i ∨ Q i) = (fun i ↦ P i ∨ (Q i ∧ ¬ P i)) := by
    funext i
    exact propext (by tauto)
  rw [e]
  exact union_eq h ha (Q := fun i ↦ Q i ∧ ¬ P i) (hb.and ha.not) N
    (fun _ _ hi hj ↦ hj.2 hi)

theorem union_triangle (h : ModelsACA0 M S) {A B C : M → Prop}
    (ha : ArithDefinable S (fun v : Fin 1 → M ↦ A (v 0)))
    (hb : ArithDefinable S (fun v : Fin 1 → M ↦ B (v 0)))
    (hc : ArithDefinable S (fun v : Fin 1 → M ↦ C (v 0))) (N : M) :
    count (fun i ↦ A i ∨ C i) N + count B N ≤
      count (fun i ↦ A i ∨ B i) N + count (fun i ↦ B i ∨ C i) N := by
  rw [split_count h hb hc N, add_comm (count B N), ← add_assoc]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (union_le h (P := fun i ↦ A i ∨ B i) (Q := fun i ↦ C i ∧ ¬ B i)
    (ha.or hb) (hc.and hb.not) N)
  exact mono h (P := fun i ↦ A i ∨ C i) (Q := fun i ↦ (A i ∨ B i) ∨ C i ∧ ¬ B i)
    (ha.or hc) ((ha.or hb).or (hc.and hb.not)) N (by intro i _; tauto)

theorem union_overlap (h : ModelsACA0 M S) {A B : M → Prop}
    (ha : ArithDefinable S (fun v : Fin 1 → M ↦ A (v 0)))
    (hb : ArithDefinable S (fun v : Fin 1 → M ↦ B (v 0))) (N : M) :
    count A N + count B N ≤
      count (fun i ↦ A i ∨ B i) N + count (fun i ↦ A i ∧ B i) N := by
  rw [split_count h ha hb N, add_assoc]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (union_le h (P := fun i ↦ B i ∧ ¬ A i) (Q := fun i ↦ A i ∧ B i)
    (hb.and ha.not) (ha.and hb) N)
  exact mono h hb (Q := fun i ↦ (B i ∧ ¬ A i) ∨ (A i ∧ B i))
    ((hb.and ha.not).or (ha.and hb)) N (by intro i _; tauto)

end BoundedHindman.VisitCount
