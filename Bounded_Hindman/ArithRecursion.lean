import Bounded_Hindman.ArithDefinability

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def ArithRecTrace (step : M → M → M) (init K c n : M) : Prop :=
  seqAt K c 0 = init ∧ ∀ i < n, seqAt K c (i + 1) = step i (seqAt K c i)

theorem ArithRecTrace.restrict {step : M → M → M} {init K c n i : M}
    (h : ArithRecTrace step init K c n) (hi : i ≤ n) : ArithRecTrace step init K c i :=
  ⟨h.1, fun j hj ↦ h.2 j (lt_of_lt_of_le hj hi)⟩

theorem arithDefinable_arithRecTrace (hI0 : ModelsISigma 0 M S)
    (step : M → M → M)
    (hstep : ArithFunction S (fun v : Fin 2 → M ↦ step (v 0) (v 1))) (init : M) :
    ArithDefinable S (fun v : Fin 3 → M ↦ ArithRecTrace step init (v 0) (v 1) (v 2)) := by
  have hbase : ArithDefinable S (fun v : Fin 3 → M ↦ seqAt (v 0) (v 1) 0 = init) :=
    (ArithFunction.seqAt hI0 (.var 0) (.var 1) (.const 0)).eq (.const init)
  have hnext : ArithFunction S (fun v : Fin 4 → M ↦
      step (v 3) (seqAt (v 0) (v 1) (v 3))) := by
    exact (hstep.comp ![(fun v : Fin 4 → M ↦ v 3),
      (fun v : Fin 4 → M ↦ seqAt (v 0) (v 1) (v 3))]
      (fun i ↦ by fin_cases i; exact .var 3
                  exact .seqAt hI0 (.var 0) (.var 1) (.var 3))).congr (fun _ ↦ rfl)
  have heq : ArithDefinable S (fun v : Fin 4 → M ↦
      seqAt (v 0) (v 1) (v 3 + 1) = step (v 3) (seqAt (v 0) (v 1) (v 3))) :=
    (ArithFunction.seqAt hI0 (.var 0) (.var 1) ((ArithFunction.var 3).add (.const 1))).eq hnext
  have hbound : ArithDefinable S (fun v : Fin 4 → M ↦ v 3 < v 2) :=
    (ArithFunction.var 3).lt (.var 2)
  exact (hbase.and (hbound.imp heq).all).congr (fun v ↦ by
    simp [ArithRecTrace, Fin.snoc]
    intro _
    rfl)

theorem arithRecTrace_unique (hACA : ModelsACA0 M S) (step : M → M → M)
    {init K c L d n : M} (hc : ArithRecTrace step init K c n)
    (hd : ArithRecTrace step init L d n) :
    ∀ i ≤ n, seqAt K c i = seqAt L d i := by
  have hP : ArithDefinable S (fun v : Fin 1 → M ↦
      v 0 ≤ n → seqAt K c (v 0) = seqAt L d (v 0)) :=
    ((ArithFunction.var 0).le (.const n)).imp
      ((ArithFunction.seqAt hACA.1.1.1 (.const K) (.const c) (.var 0)).eq
        (.seqAt hACA.1.1.1 (.const L) (.const d) (.var 0)))
  have h0 : (0 : M) ≤ n → seqAt K c 0 = seqAt L d 0 := fun _ ↦ hc.1.trans hd.1.symm
  have hs (i : M) (hi : i ≤ n → seqAt K c i = seqAt L d i) :
      i + 1 ≤ n → seqAt K c (i + 1) = seqAt L d (i + 1) := by
    intro hi1
    have hin : i < n := ExpArith.add_one_le_iff.mp hi1
    calc
      seqAt K c (i + 1) = step i (seqAt K c i) := hc.2 i hin
      _ = step i (seqAt L d i) := congrArg (step i) (hi (le_of_lt hin))
      _ = seqAt L d (i + 1) := (hd.2 i hin).symm
  exact hP.induction hACA h0 hs

theorem exists_arith_recursion (hACA : ModelsACA0 M S)
    (step : M → M → M)
    (hstep : ArithFunction S (fun v : Fin 2 → M ↦ step (v 0) (v 1))) (init : M) :
    ∃ u : M → M, IsCodedFun M S u ∧ u 0 = init ∧
      ∀ n : M, u (n + 1) = step n (u n) := by
  classical
  have hstepCode : IsCodedFun M S
      (fun p ↦ step (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p)) := hstep.isCodedFun₂ hACA
  have hex (n : M) : ∃ p : M × M, ArithRecTrace step init p.1 p.2 n := by
    obtain ⟨K, c, _, h0, hs⟩ := hACA.1.exists_primRec_trace step hstepCode init n
    exact ⟨(K, c), h0, hs⟩
  let tr : M → M × M := fun n ↦ Classical.choose (hex n)
  have htr (n : M) : ArithRecTrace step init (tr n).1 (tr n).2 n :=
    Classical.choose_spec (hex n)
  let u : M → M := fun n ↦ seqAt (tr n).1 (tr n).2 n
  have hu_eq (K c n : M) (hc : ArithRecTrace step init K c n) : u n = seqAt K c n :=
    arithRecTrace_unique hACA step (htr n) hc n le_rfl
  have hu0 : u 0 = init := (htr 0).1
  have hus (n : M) : u (n + 1) = step n (u n) := by
    rw [hu_eq (tr (n + 1)).1 (tr (n + 1)).2 n
      ((htr (n + 1)).restrict (le_of_lt (ExpArith.lt_add_one n)))]
    exact (htr (n + 1)).2 n (ExpArith.lt_add_one n)
  have htrace : ArithDefinable S (fun v : Fin 4 → M ↦
      ArithRecTrace step init (v 2) (v 3) (v 0)) :=
    (arithDefinable_arithRecTrace hACA.1.1.1 step hstep init).reindex ![2, 3, 0]
  have hvalue : ArithDefinable S (fun v : Fin 4 → M ↦ seqAt (v 2) (v 3) (v 0) = v 1) :=
    (ArithFunction.seqAt hACA.1.1.1 (.var 2) (.var 3) (.var 0)).eq (.var 1)
  have huArith : ArithFunction S (fun v : Fin 1 → M ↦ u (v 0)) := by
    exact ((htrace.and hvalue).ex.ex).congr (fun v ↦ by
      simp [Fin.snoc]
      constructor
      · rintro ⟨K, c, hc, hval⟩
        exact (hu_eq K c (v 0) hc).trans hval
      · intro h
        exact ⟨(tr (v 0)).1, (tr (v 0)).2, htr (v 0), h⟩)
  exact ⟨u, huArith.isCodedFun hACA, hu0, hus⟩

theorem arithDefinable_arithRecTrace_family (hI0 : ModelsISigma 0 M S)
    (step : M → M → M → M)
    (hstep : ArithFunction S (fun v : Fin 3 → M ↦ step (v 0) (v 1) (v 2)))
    (init : M → M) (hinit : ArithFunction S (fun v : Fin 1 → M ↦ init (v 0))) :
    ArithDefinable S (fun v : Fin 4 → M ↦
      ArithRecTrace (step (v 0)) (init (v 0)) (v 1) (v 2) (v 3)) := by
  have hbase : ArithDefinable S (fun v : Fin 4 → M ↦ seqAt (v 1) (v 2) 0 = init (v 0)) :=
    (ArithFunction.seqAt hI0 (.var 1) (.var 2) (.const 0)).eq (hinit.reindex ![0])
  have hnext : ArithFunction S (fun v : Fin 5 → M ↦
      step (v 0) (v 4) (seqAt (v 1) (v 2) (v 4))) := by
    exact (hstep.comp ![(fun v : Fin 5 → M ↦ v 0), (fun v : Fin 5 → M ↦ v 4),
      (fun v : Fin 5 → M ↦ seqAt (v 1) (v 2) (v 4))]
      (fun i ↦ by fin_cases i; exact .var 0
                  exact .var 4
                  exact .seqAt hI0 (.var 1) (.var 2) (.var 4))).congr (fun _ ↦ rfl)
  have heq : ArithDefinable S (fun v : Fin 5 → M ↦
      seqAt (v 1) (v 2) (v 4 + 1) = step (v 0) (v 4) (seqAt (v 1) (v 2) (v 4))) :=
    (ArithFunction.seqAt hI0 (.var 1) (.var 2) ((ArithFunction.var 4).add (.const 1))).eq hnext
  have hbound : ArithDefinable S (fun v : Fin 5 → M ↦ v 4 < v 3) :=
    (ArithFunction.var 4).lt (.var 3)
  exact (hbase.and (hbound.imp heq).all).congr (fun v ↦ by
    simp [ArithRecTrace, Fin.snoc]
    intro _
    rfl)

theorem exists_arith_recursion_family (hACA : ModelsACA0 M S)
    (step : M → M → M → M)
    (hstep : ArithFunction S (fun v : Fin 3 → M ↦ step (v 0) (v 1) (v 2)))
    (init : M → M) (hinit : ArithFunction S (fun v : Fin 1 → M ↦ init (v 0))) :
    ∃ u : M → M → M,
      ArithFunction S (fun v : Fin 2 → M ↦ u (v 0) (v 1)) ∧
      (∀ a : M, u a 0 = init a) ∧
      ∀ a n : M, u a (n + 1) = step a n (u a n) := by
  classical
  have hstep_a (a : M) : ArithFunction S (fun v : Fin 2 → M ↦ step a (v 0) (v 1)) := by
    exact (hstep.comp ![(fun _ : Fin 2 → M ↦ a), (fun v : Fin 2 → M ↦ v 0),
      (fun v : Fin 2 → M ↦ v 1)]
      (fun i ↦ by fin_cases i; exact .const a
                  exact .var 0
                  exact .var 1)).congr (fun _ ↦ rfl)
  have hex (a n : M) : ∃ p : M × M, ArithRecTrace (step a) (init a) p.1 p.2 n := by
    obtain ⟨K, c, _, h0, hs⟩ := hACA.1.exists_primRec_trace (step a)
      ((hstep_a a).isCodedFun₂ hACA) (init a) n
    exact ⟨(K, c), h0, hs⟩
  let tr : M → M → M × M := fun a n ↦ Classical.choose (hex a n)
  have htr (a n : M) : ArithRecTrace (step a) (init a) (tr a n).1 (tr a n).2 n :=
    Classical.choose_spec (hex a n)
  let u : M → M → M := fun a n ↦ seqAt (tr a n).1 (tr a n).2 n
  have hu_eq (a K c n : M) (hc : ArithRecTrace (step a) (init a) K c n) :
      u a n = seqAt K c n := arithRecTrace_unique hACA (step a) (htr a n) hc n le_rfl
  have hu0 (a : M) : u a 0 = init a := (htr a 0).1
  have hus (a n : M) : u a (n + 1) = step a n (u a n) := by
    rw [hu_eq a (tr a (n + 1)).1 (tr a (n + 1)).2 n
      ((htr a (n + 1)).restrict (le_of_lt (ExpArith.lt_add_one n)))]
    exact (htr a (n + 1)).2 n (ExpArith.lt_add_one n)
  have htrace : ArithDefinable S (fun v : Fin 5 → M ↦
      ArithRecTrace (step (v 0)) (init (v 0)) (v 3) (v 4) (v 1)) :=
    (arithDefinable_arithRecTrace_family hACA.1.1.1 step hstep init hinit).reindex ![0, 3, 4, 1]
  have hvalue : ArithDefinable S (fun v : Fin 5 → M ↦ seqAt (v 3) (v 4) (v 1) = v 2) :=
    (ArithFunction.seqAt hACA.1.1.1 (.var 3) (.var 4) (.var 1)).eq (.var 2)
  have huArith : ArithFunction S (fun v : Fin 2 → M ↦ u (v 0) (v 1)) := by
    exact ((htrace.and hvalue).ex.ex).congr (fun v ↦ by
      simp [Fin.snoc]
      constructor
      · rintro ⟨K, c, hc, hval⟩
        exact (hu_eq (v 0) K c (v 1) hc).trans hval
      · intro h
        exact ⟨(tr (v 0) (v 1)).1, (tr (v 0) (v 1)).2, htr (v 0) (v 1), h⟩)
  exact ⟨u, huArith, hu0, hus⟩

end BoundedHindman
