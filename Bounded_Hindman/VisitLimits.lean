import Bounded_Hindman.TransferBase
import Bounded_Hindman.CodedJoinings

namespace BoundedHindman.VisitCount
open ExpArith ReindexAction Filter
variable {M : Type*} [ExpArith M] {S : Set (Set M)}


/-- Along the selected lengths every arithmetically indexed threshold test stabilizes. -/
private theorem stabilize (h : ModelsACA0 M S) (F : M → M → Prop)
    (hf : ArithDefinable S (fun v : Fin 2 → M ↦ F (v 0) (v 1))) :
    ∃ a : M → M, IsCodedFun M S a ∧ (∀ i, i < a i) ∧
      ∀ t, (∀ᶠ i in atTop, F (a i) t) ∨ (∀ᶠ i in atTop, ¬ F (a i) t) := by
  classical
  let f (i j : M) := if F i j then (1 : M) else 0
  have hF : ArithFunction S (fun v : Fin 2 → M ↦ f (v 0) (v 1)) :=
    ArithFunction.ite hf (.const 1) (.const 0)
  let W : CodedWordFamily M S 2 :=
    ⟨fun i ↦ ⟨f i, (show ArithFunction S (fun v : Fin 1 → M ↦ f i (v 0)) from
      (hF.comp ![fun _ ↦ i, fun v ↦ v 0] (by
        intro j
        fin_cases j
        · exact .const i
        · exact .var 0))).isCodedFun h,
      fun j ↦ by
        dsimp [f]
        split
        · simp
        · exact ExpArith.two_pos⟩, hF⟩
  obtain ⟨w, hw⟩ := W.exists_cofinal_limit h (K := 1) (by rw [exp2_one])
  obtain ⟨a, ha, hal⟩ := W.exists_match_times h w hw id (.var 0)
  refine ⟨a, ha, fun i ↦ (hal i).1, fun t ↦ ?_⟩
  have he : ∀ᶠ i in atTop, f (a i) t = w t :=
    (eventually_gt_atTop t).mono fun i hi ↦ (hal i).2 t hi
  by_cases ht : w t = 1
  · left
    exact he.mono fun i hi ↦ by simpa [f] using hi.trans ht
  · right
    exact he.mono fun i hi hi' ↦ ht (hi.symm.trans (ite_eq_left hi'))

variable (h : ModelsACA0 M S) (u : M) (w q : CodedWord M S 3)

private def test (n i : M) : Prop :=
  let k := mUnpair1 i
  let b := mUnpair2 (mUnpair1 (mUnpair2 i))
  let a := mUnpair1 (mUnpair1 (mUnpair2 i))
  let l := mUnpair2 (mUnpair2 i)
  b * n ≤ k * count (Hit h u (oneSidedShift.act h a w) q l) n

private theorem arith_test :
    ArithDefinable S (fun v : Fin 2 → M ↦ test h u w q (v 0) (v 1)) := by
  have hi := ArithFunction.var (S := S) (M := M) (1 : Fin 2)
  have hk := ArithFunction.mUnpair1 h.1.1.1 hi
  have hj := ArithFunction.mUnpair2 h.1.1.1 hi
  have hl := ArithFunction.mUnpair2 h.1.1.1 hj
  have hab := ArithFunction.mUnpair1 h.1.1.1 hj
  have ha := ArithFunction.mUnpair1 h.1.1.1 hab
  have hb := ArithFunction.mUnpair2 h.1.1.1 hab
  exact (hb.mul (.var 0)).le (hk.mul (arith_count h (P := fun v ↦
    Hit h u (oneSidedShift.act h (mUnpair1 (mUnpair1 (mUnpair2 (v 1)))) w)
      q (mUnpair2 (mUnpair2 (v 1))))
    (arith_hit_orbit h u w q (ha.reindex Fin.castSucc) (hl.reindex Fin.castSucc)
      (.var (Fin.last 2))) (.var 0)))

/-- Simultaneous coarse upper and lower bounds for bounded hitting sums.
The denominator k ranges over the arithmetic model, not just standard integers. -/
def Balanced (N : M → M) : Prop :=
  ∀ k : M, ∃ b a l : M,
    (∀ᶠ i in atTop, b * N i ≤ k * count (Hit h u (oneSidedShift.act h a w) q l) (N i)) ∧
    ∀ a' l' : M, ∀ᶠ i in atTop,
      k * count (Hit h u (oneSidedShift.act h a' w) q l') (N i) < (b+1) * N i

theorem balanced_lengths (G : M → Prop)
    (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0))) (hg : Positive G) :
    ∃ (N : M → M) (K : M), (∀ i, i < N i) ∧
      (∀ i, N i ≤ K * count G (N i)) ∧ Balanced h u w q N := by
  obtain ⟨K,hK⟩ := hg
  have hchoice : ArithDefinable S (fun v : Fin 2 → M ↦
      v 0 < v 1 ∧ v 1 ≤ K * count G (v 1)) :=
    ((ArithFunction.var 0).lt (.var 1)).and ((ArithFunction.var 1).le
      ((ArithFunction.const K).mul (arith_count_fixed h hG (.var 1))))
  obtain ⟨m,hm,hml⟩ := ArithDefinable.exists_coded_choice (R := fun i n ↦
    i < n ∧ n ≤ K * count G n) hchoice h hK
  have hfm := ArithFunction.of_isCodedFun h.1.1.1 hm
  have hf : ArithDefinable S (fun v : Fin 2 → M ↦ test h u w q (m (v 0)) (v 1)) :=
    (arith_test h u w q).comp ![fun v ↦ m (v 0), fun v ↦ v 1] (by
      intro j
      fin_cases j
      · exact hfm.reindex (fun _ ↦ 0)
      · exact .var 1)
  obtain ⟨a,ha,hai,he⟩ := stabilize h (fun i t ↦ test h u w q (m i) t) hf
  let N := m ∘ a
  have hN (i : M) : i < N i := (hai i).trans (hml _).1
  refine ⟨N,K,hN,fun i ↦ (hml _).2,fun k ↦ ?_⟩
  let P (b j l i : M) := b * N i ≤ k * count (Hit h u (oneSidedShift.act h j w) q l) (N i)
  have hdec (b j l : M) : (∀ᶠ i in atTop, P b j l i) ∨ (∀ᶠ i in atTop, ¬ P b j l i) := by
    simpa only [test, mUnpair1_mPair h.1.1.1, mUnpair2_mPair h.1.1.1, P,N,
      Function.comp_apply] using he (mPair k (mPair (mPair j b) l))
  let A : Set M := {b | ∃ j l : M, ∀ᶠ i in atTop, P b j l i}
  have hA : A ∈ S := by
    have hn : ArithFunction S (fun v : Fin 5 → M ↦ N (v 4)) :=
      (hfm.comp ![fun v ↦ a (v 4)] (by
        intro t
        fin_cases t
        exact (ArithFunction.of_isCodedFun h.1.1.1 ha).reindex (fun _ ↦ 4)))
    have hc := arith_count h (P := fun v : Fin 5 → M ↦
        Hit h u (oneSidedShift.act h (v 1) w) q (v 2))
      (arith_hit_orbit h u w q (.var 1) (.var 2) (.var 5)) hn
    have he' := ((ArithFunction.var 3).le (.var 4)).imp
      (((ArithFunction.var 0).mul hn).le ((ArithFunction.const k).mul hc))
    have hmemb := he'.all.ex.ex.ex.comprehension h
    convert hmemb using 1
    ext b
    simp [A,P,Filter.eventually_atTop, Fin.snoc]
  have hzero : 0 ∈ A := ⟨0,0,Eventually.of_forall (fun i ↦ by simp [P])⟩
  have hbd : ∀ b ∈ A, b < k+1 := by
    rintro b ⟨j,l,hb⟩
    obtain ⟨i,hi⟩ := hb.exists
    exact ExpArith.lt_add_one_iff.mpr (le_of_mul_le_mul_right
      (hi.trans (mul_le_mul_right (count_le h (arith_hit h u _ q l) _) k))
      (lt_of_le_of_lt zero_le (hN i)))
  obtain ⟨b,⟨j,l,hb⟩,hmax⟩ := bounded_image_has_max h.1 A hA ⟨0,hzero⟩ id
    ((ArithFunction.var (0 : Fin 1)).isCodedFun h) (k+1) hbd
  refine ⟨b,j,l,hb,fun j' l' ↦ ?_⟩
  rcases hdec (b+1) j' l' with hyes | hno
  · exact False.elim ((not_le.mpr (ExpArith.lt_add_one b)) (hmax _ ⟨j',l',hyes⟩))
  exact hno.mono fun _ hi ↦ lt_of_not_ge hi

end BoundedHindman.VisitCount
