import Bounded_Hindman.CofinalTrees
import Bounded_Hindman.Minimalization

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace ReindexAction

theorem act_time_surjective_on_tree (A : ReindexAction M S) (hACA : ModelsACA0 M S)
    {r K : M} (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hT : T.UnboundedLengths) (hinv : T.ForwardInvariant hACA A)
    (hdense : T.DenseOrbits hACA A) (t : M) :
    ∀ v : CodedWord M S r, T.HasPath v →
      ∃ w : CodedWord M S r, T.HasPath w ∧ A.act hACA t w = v := by
  intro v hv
  obtain ⟨w, hw⟩ := T.hasPath_of_unbounded hACA hT
  have hcomm (q : M) : A.act hACA t (A.act hACA q w) =
      A.act hACA q (A.act hACA t w) := by
    rw [← A.act_add, ← A.act_add, add_comm]
  let P : M → M → Prop := fun n q ↦ WordAgree (A.act hACA t (A.act hACA q w)) v n
  have hP : ArithDefinable S (fun x : Fin 2 → M ↦ P (x 0) (x 1)) := by
    have hi : ArithFunction S (fun x : Fin 3 → M ↦ A.idx (x 1) (A.idx t (x 2))) :=
      A.idx_comp_arith (ArithFunction.var 1)
        (A.idx_comp_arith (ArithFunction.const t) (ArithFunction.var 2))
    have hwv := ArithFunction.of_isCodedFun hACA.1.1.1 w.coded
    have hvv := ArithFunction.of_isCodedFun hACA.1.1.1 v.coded
    have hwval : ArithFunction S (fun x : Fin 3 → M ↦ w (A.idx (x 1) (A.idx t (x 2)))) :=
      (hwv.comp (fun _ ↦ fun x : Fin 3 → M ↦ A.idx (x 1) (A.idx t (x 2)))
        (fun _ ↦ hi)).congr (fun _ ↦ rfl)
    have hvval : ArithFunction S (fun x : Fin 3 → M ↦ v (x 2)) :=
      hvv.reindex (fun _ ↦ 2)
    exact (((ArithFunction.var (2 : Fin 3)).lt (ArithFunction.var 0)).imp
      (hwval.eq hvval)).all.congr (fun x ↦ by simp [P, WordAgree, Fin.snoc, act_apply])
  have htotal (n : M) : ∃ q : M, P n q := by
    obtain ⟨q, hq⟩ := hdense (A.act hACA t w) (hinv w hw t) v hv n
    exact ⟨q, by simpa only [P, hcomm] using hq⟩
  obtain ⟨q, hqcode, hq⟩ := hP.exists_coded_choice hACA htotal
  let F : CodedWordFamily M S r := {
    word := fun n ↦ A.act hACA (q n) w
    arith := by
      have hqv : ArithFunction S (fun x : Fin 2 → M ↦ q (x 0)) :=
        (ArithFunction.of_isCodedFun hACA.1.1.1 hqcode).reindex (fun _ ↦ 0)
      have hi := A.idx_comp_arith hqv (ArithFunction.var 1)
      exact ((ArithFunction.of_isCodedFun hACA.1.1.1 w.coded).comp
        (fun _ ↦ fun x : Fin 2 → M ↦ A.idx (q (x 0)) (x 1))
        (fun _ ↦ hi)).congr (fun _ ↦ rfl) }
  obtain ⟨u, hu⟩ := F.exists_cofinal_limit hACA hr
  refine ⟨u, F.hasPath_of_cofinalLimit T hu (fun n ↦ hinv w hw (q n)), ?_⟩
  apply CodedWord.ext
  intro i
  obtain ⟨a, ha, hagree⟩ := hu (A.bound t (i + 1)) i
  have hi : A.idx t i < A.bound t (i + 1) :=
    A.idx_lt_bound t (i + 1) i (ExpArith.lt_add_one i)
  have heq : A.act hACA t (F a) i = A.act hACA t u i := hagree (A.idx t i) hi
  exact heq.symm.trans (hq a i ha)

theorem act_surjective_on_tree (A : ReindexAction M S) (hACA : ModelsACA0 M S)
    {r K : M} (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hT : T.UnboundedLengths) (hinv : T.ForwardInvariant hACA A)
    (hdense : T.DenseOrbits hACA A) :
    ∀ v : CodedWord M S r, T.HasPath v →
      ∃ w : CodedWord M S r, T.HasPath w ∧ A.act hACA 1 w = v :=
  A.act_time_surjective_on_tree hACA hr T hT hinv hdense 1

theorem exists_minimal_onto_subsystem (A : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r K : M} (hr : r ≤ exp2 K)
    (T : WordTree M S r K) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant hACA A) :
    ∃ U : WordTree M S r K, U.UnboundedLengths ∧
      (∀ w, U.HasPath w → T.HasPath w) ∧
      U.ForwardInvariant hACA A ∧ U.UniformCylinderReturns hACA A ∧
      U.DenseOrbits hACA A ∧
      (∀ v : CodedWord M S r, U.HasPath v →
        ∃ w : CodedWord M S r, U.HasPath w ∧ A.act hACA 1 w = v) := by
  obtain ⟨U, hU, hsub, hUi, hret, hdense⟩ := A.exists_minimal_subsystem hACA hr T hT hinv
  exact ⟨U, hU, hsub, hUi, hret, hdense, A.act_surjective_on_tree hACA hr U hU hUi hdense⟩

end ReindexAction

end BoundedHindman
