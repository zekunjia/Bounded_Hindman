import Bounded_Hindman.LanguageLimits

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace ReindexAction

variable (D : ReindexAction M S)

def FiberNode {r K : M} (T : WordTree M S r K) (w : CodedWord M S r)
    (t p : M) : Prop :=
  p ∈ T.nodes ∧ ∀ i : M, D.idx t i < mUnpair1 p →
    seqAt K (mUnpair2 p) (D.idx t i) = w i

theorem fiberNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) :
    ArithDefinable S (fun v : Fin 2 → M ↦ D.FiberNode T w (v 0) (v 1)) := by
  have hi : ArithFunction S (fun v : Fin 3 → M ↦ D.idx (v 0) (v 2)) :=
    D.idx_comp_arith (ArithFunction.var 0) (ArithFunction.var 2)
  have hlen : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hcode : ArithFunction S (fun v : Fin 3 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)
  have hw : ArithFunction S (fun v : Fin 3 → M ↦ w (v 2)) :=
    (ArithFunction.of_isCodedFun hI0 w.coded).reindex (fun _ ↦ 2)
  have hval := (ArithFunction.seqAt hI0 (ArithFunction.const K) hcode hi).eq hw
  exact ((ArithDefinable.mem T.coded (1 : Fin 2)).and ((hi.lt hlen).imp hval).all).congr
    (fun v ↦ by simp [FiberNode, Fin.snoc])

noncomputable def fiberTree (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) (t : M) : WordTree M S r K where
  nodes := {p | D.FiberNode T w t p}
  coded := by
    have h := (D.fiberNode_arith hACA.1.1.1 T w).comp
      ![(fun _ : Fin 1 → M ↦ t), (fun v : Fin 1 → M ↦ v 0)]
      (fun i ↦ by fin_cases i; exact ArithFunction.const t; exact ArithFunction.var 0)
    exact h.comprehension hACA
  valid := fun p hp ↦ T.valid p hp.1
  prefix_closed := by
    intro p q hp hq hpq
    refine ⟨T.prefix_closed p q hp hq.1 hpq, fun i hi ↦ ?_⟩
    exact (hpq.2 (D.idx t i) hi).trans (hq.2 i (hi.trans_le hpq.1))

theorem fiber_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (w v : CodedWord M S r) (t : M) :
    (D.fiberTree hACA T w t).HasPath v ↔ T.HasPath v ∧ D.act hACA t v = w := by
  constructor
  · intro hv
    refine ⟨fun n ↦ ?_, CodedWord.ext (fun i ↦ ?_)⟩
    · obtain ⟨c, hc, hcT, _⟩ := hv n
      exact ⟨c, hc, hcT⟩
    · obtain ⟨c, hc, _, hfiber⟩ := hv (D.idx t i + 1)
      have hi : D.idx t i < mUnpair1 (mPair (D.idx t i + 1) c) := by
        rw [mUnpair1_mPair hACA.1.1.1]
        exact ExpArith.lt_add_one _
      have heq := hfiber i hi
      rw [mUnpair2_mPair hACA.1.1.1] at heq
      exact (hc.2 (D.idx t i) (ExpArith.lt_add_one _)).symm.trans heq
  · rintro ⟨hv, heq⟩ n
    obtain ⟨c, hc, hcT⟩ := hv n
    refine ⟨c, hc, hcT, fun i hi ↦ ?_⟩
    rw [mUnpair1_mPair hACA.1.1.1] at hi
    rw [mUnpair2_mPair hACA.1.1.1]
    exact (hc.2 (D.idx t i) hi).trans (congrArg (fun z : CodedWord M S r ↦ z i) heq)

def FiberBound {r K : M} (T : WordTree M S r K) (w : CodedWord M S r)
    (t n : M) : Prop := ∀ p : M, D.FiberNode T w t p → mUnpair1 p < n

theorem fiberBound_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (w : CodedWord M S r) :
    ArithDefinable S (fun v : Fin 2 → M ↦ D.FiberBound T w (v 0) (v 1)) := by
  have hnode := (D.fiberNode_arith hI0 T w).reindex ![(0 : Fin 3), 2]
  have hlt := (ArithFunction.mUnpair1 hI0 (ArithFunction.var (2 : Fin 3))).lt
    (ArithFunction.var 1)
  exact (hnode.imp hlt).all.congr (fun v ↦ by simp [FiberBound, Fin.snoc])

end ReindexAction

namespace LanguageLimit

theorem finite_action_cover (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) (D : ReindexAction M S) (Q : M)
    (w : CodedWord M S r)
    (hcover : ∀ a : M, ∃ t : M, t ≤ Q ∧ ∃ v : CodedWord M S r,
      (F a).HasPath v ∧ D.act hACA t v = w) :
    ∃ t : M, t ≤ Q ∧ ∃ v : CodedWord M S r,
      (tree hACA F A hA hcof).HasPath v ∧ D.act hACA t v = w := by
  classical
  let B := tree hACA F A hA hcof
  by_contra hmiss
  have htotal (t : M) (ht : t < Q + 1) : ∃ n : M, D.FiberBound B w t n := by
    by_contra hn
    have hU : (D.fiberTree hACA B w t).UnboundedLengths := by
      intro n
      by_contra hno
      apply hn
      refine ⟨n, fun p hp ↦ ?_⟩
      exact not_le.mp (fun hnp ↦ hno ⟨p, hp, hnp⟩)
    obtain ⟨v, hv⟩ := (D.fiberTree hACA B w t).hasPath_of_unbounded hACA hU
    exact hmiss ⟨t, ExpArith.lt_add_one_iff.mp ht, v,
      (D.fiber_hasPath_iff hACA B w v t).mp hv⟩
  obtain ⟨d, hd⟩ := (D.fiberBound_arith hACA.1.1.1 B w).collection hACA (Q + 1) htotal
  obtain ⟨a, _, hmatch⟩ := finite_language_matching hACA F A hA hcof d 0
  obtain ⟨t, ht, v, hv, heq⟩ := hcover a
  obtain ⟨c, hc, _⟩ := hv d
  have hp := hc.isCodedSeq hACA.1.1.1
  have hlen : mUnpair1 (mPair d c) = d := mUnpair1_mPair hACA.1.1.1 _ _
  have hpLive : B.Live (mPair d c) := (hmatch _ hp hlen.le).mp
    ((F a).live_of_path hACA hp hv ((nodeAgrees_pair_iff hACA.1.1.1 v).mpr hc.2))
  have hpFiber : D.FiberNode B w t (mPair d c) := by
    refine ⟨B.mem_of_live hACA hpLive, fun i hi ↦ ?_⟩
    rw [hlen] at hi
    rw [mUnpair2_mPair hACA.1.1.1]
    exact (hc.2 (D.idx t i) hi).trans (congrArg (fun z : CodedWord M S r ↦ z i) heq)
  obtain ⟨n, hnd, hn⟩ := hd t (ExpArith.lt_add_one_iff.mpr ht)
  have hdn := hn _ hpFiber
  rw [hlen] at hdn
  exact (not_lt_of_ge hnd.le) hdn

end LanguageLimit

end BoundedHindman
