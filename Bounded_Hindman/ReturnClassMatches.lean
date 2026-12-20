import Bounded_Hindman.ReturnClassBase
import Bounded_Hindman.DirectSource

namespace BoundedHindman.ReturnClass

open ExpArith ReindexAction CodedWord

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "Tree" => WordTree M S 3 2
local notation "P" => CodedWord.pair h three_pos
local notation "prod" => productAction h
local notation "D" => ReindexAction.oneSidedShift (M := M) (S := S)

/-- A finite certificate which forces a displacement small simultaneously
for all invariant tests at the limit. -/
def Match (A : ReindexAction M S) (V w w₁ : W) (r t : M) : Prop :=
  WordAgree (A.act h t V) V r ∧ ∃ n b : M,
    WordAgree (oneSidedShift.act h n w) w₁ r ∧
    WordAgree (oneSidedShift.act h (b + (t+n)) w) (oneSidedShift.act h b w) r

theorem match_arith (A : ReindexAction M S) (V w w₁ : W) :
    ArithDefinable S (fun v : Fin 2 → M ↦ Match h A V w w₁ (v 0) (v 1)) := by
  let F := oneSidedShift.orbitFamily h w
  have h₁ := (A.orbitFamily h V).agrees_arith h.1.1.1 V
    (.var (1 : Fin 2)) (.var 0)
  have h₂ := F.agrees_arith h.1.1.1 w₁ (.var (2 : Fin 4)) (.var 0)
  have h₃ := F.eval_arith ((ArithFunction.var (3 : Fin 5)).add ((ArithFunction.var 1).add (.var 2))) (.var 4)
  have h₄ := F.eval_arith (.var (3 : Fin 5)) (.var 4)
  have h₅ := (((ArithFunction.var (4 : Fin 5)).lt (.var 0)).imp (h₃.eq h₄)).all
  exact (h₁.and ((h₂.and h₅).ex.ex)).congr (fun _ ↦ Iff.rfl)

/-- Instead of bounding the number of prefix sums, use the compactness
of the coded sequence of prefix sums to find a repeated block. -/
theorem exists_match (A : ReindexAction M S) (V w w₁ : W)
    (hcopy : ∀ L : M, ∃ n : M,
      WordAgree (A.act h n V) V L ∧ WordAgree (oneSidedShift.act h n w) w₁ L)
    (r : M) : ∃ t : M, Match h A V w w₁ r t := by
  let R (s n : M) := WordAgree (oneSidedShift.act h n w) w₁ r ∧
    ∀ u ≤ s, WordAgree (A.act h n V) V (A.bound u r)
  have hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)) := by
    have hf := (oneSidedShift.orbitFamily h w).agrees_arith h.1.1.1 w₁
      (.var (1 : Fin 2)) (.const r)
    have hg := (A.orbitFamily h V).agrees_arith h.1.1.1 V
      (.var (1 : Fin 3)) (A.bound_comp_arith (.var 2) (.const r))
    exact (hf.and (((ArithFunction.var 2).le (.var 0)).imp hg).all).congr (fun _ ↦ Iff.rfl)
  have htot (s : M) : ∃ n : M, R s n := by
    obtain ⟨L,hL⟩ := Direct.finite_arith_function_bound h (fun u ↦ A.bound u r)
      (A.bound_comp_arith (.var 0) (.const r)) (s+1)
    obtain ⟨n,hv,hw⟩ := hcopy (r+L)
    exact ⟨n,hw.mono le_self_add,fun u hu ↦
      hv.mono ((hL u (hu.trans_lt (ExpArith.lt_add_one _))).le.trans le_add_self)⟩
  obtain ⟨n,hn,hn'⟩ := hR.exists_coded_choice h htot
  have hstep : ArithFunction S (fun v : Fin 2 → M ↦ v 1 + n (v 1)) :=
    (ArithFunction.var 1).add ((ArithFunction.of_isCodedFun h.1.1.1 hn).reindex (fun _ ↦ 1))
  obtain ⟨s,hs,_,hrec⟩ := exists_arith_recursion h (fun _ a ↦ a + n a) hstep 0
  let F := (oneSidedShift.orbitFamily h w).reindex h s hs
  obtain ⟨z,hz⟩ := F.exists_cofinal_limit h three_width
  obtain ⟨i,_,hi⟩ := hz r 0
  obtain ⟨j,hij,hj⟩ := hz r i
  obtain ⟨k, hk⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hij)
  have hj' : j = i+k+1 := by rw [hk]; ac_rfl
  let Q (a : M) := ∃ t : M, s (i+a) = s i + t ∧ WordAgree (A.act h t V) V r
  have hQ : ArithDefinable S (fun v : Fin 1 → M ↦ Q (v 0)) := by
    have ha := (ArithFunction.of_isCodedFun h.1.1.1 hs).comp
      (fun _ ↦ fun v : Fin 2 → M ↦ i + v 0)
      (fun _ ↦ (ArithFunction.const i).add (.var 0))
    have hb := (A.orbitFamily h V).agrees_arith h.1.1.1 V
      (.var (1 : Fin 2)) (.const r)
    exact (((ha.eq ((ArithFunction.const (s i)).add (.var 1))).and hb).ex).congr
      (fun _ ↦ Iff.rfl)
  have hbase : Q 0 := by
    refine ⟨0, by simp, ?_⟩
    rw [act_zero]
    exact WordAgree.refl V r
  have hsucc (a : M) (ha : Q a) : Q (a+1) := by
    obtain ⟨t,ht,hv⟩ := ha
    have hle : t ≤ s (i+a) := le_add_self.trans_eq ht.symm
    refine ⟨t+n (s (i+a)), ?_, ?_⟩
    · rw [← add_assoc, hrec, ← add_assoc, ← ht]
    · rw [A.act_add]
      exact (A.act_agree h t r ((hn' _).2 t hle)).trans hv
  obtain ⟨t,ht,hv⟩ := (hQ.induction h hbase hsucc k : Q k)
  refine ⟨t,hv,n (s (i+k)),s i,(hn' _).1,?_⟩
  have hsj : s j = s i + (t + n (s (i+k))) := by
    rw [hj',hrec,← add_assoc,← ht]
    rfl
  rw [← hsj]
  exact hj.trans hi.symm

end BoundedHindman.ReturnClass
