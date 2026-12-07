import Bounded_Hindman.TreeCompactness
import Bounded_Hindman.ReindexDynamics

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure CodedWordFamily (M : Type*) [ExpArith M] (S : Set (Set M)) (r : M) where
  word : M → CodedWord M S r
  arith : ArithFunction S (fun v : Fin 2 → M ↦ word (v 0) (v 1))

instance {r : M} : CoeFun (CodedWordFamily M S r)
    (fun _ ↦ M → CodedWord M S r) := ⟨CodedWordFamily.word⟩

namespace CodedWordFamily

theorem eval_arith {r : M} (F : CodedWordFamily M S r) {n : ℕ}
    {i j : (Fin n → M) → M} (hi : ArithFunction S i) (hj : ArithFunction S j) :
    ArithFunction S (fun v ↦ F (i v) (j v)) := by
  exact (F.arith.comp ![i, j] (fun k ↦ by fin_cases k <;> assumption)).congr (fun _ ↦ rfl)

theorem nodeAgrees_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : CodedWordFamily M S r) {n : ℕ} {p i : (Fin n → M) → M}
    (hp : ArithFunction S p) (hi : ArithFunction S i) :
    ArithDefinable S (fun v ↦ NodeAgrees K (p v) (F (i v))) := by
  have hlen := ArithFunction.mUnpair1 hI0 hp
  have hcode := ArithFunction.mUnpair2 hI0 hp
  have hj : ArithFunction S (fun v : Fin (n + 1) → M ↦ v (Fin.last n)) :=
    ArithFunction.var _
  have hval := (ArithFunction.seqAt hI0 (ArithFunction.const K)
    (hcode.reindex Fin.castSucc) hj).eq (F.eval_arith (hi.reindex Fin.castSucc) hj)
  exact ((hj.lt (hlen.reindex Fin.castSucc)).imp hval).all.congr (fun v ↦ by
    simp only [NodeAgrees, Fin.snoc_comp_castSucc, Fin.snoc_last])

theorem wordPrefix_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : CodedWordFamily M S r) (n : M) :
    ArithDefinable S (fun v : Fin 2 → M ↦ WordPrefix K (F (v 0)) n (v 1)) := by
  have hcode : ArithDefinable S (fun v : Fin 2 → M ↦ v 1 < exp2 (K * n)) :=
    (ArithFunction.var 1).lt (ArithFunction.const _)
  have hval : ArithDefinable S (fun v : Fin 3 → M ↦
      seqAt K (v 1) (v 2) = F (v 0) (v 2)) :=
    (ArithFunction.seqAt hI0 (ArithFunction.const K) (ArithFunction.var 1)
      (ArithFunction.var 2)).eq (F.eval_arith (ArithFunction.var 0) (ArithFunction.var 2))
  have hbound : ArithDefinable S (fun v : Fin 3 → M ↦ v 2 < n) :=
    (ArithFunction.var 2).lt (ArithFunction.const n)
  exact (hcode.and (hbound.imp hval).all).congr (fun v ↦ by simp [WordPrefix, Fin.snoc])

def CofinalNode {r : M} (F : CodedWordFamily M S r) (K p : M) : Prop :=
  IsCodedSeqM r K p ∧ ∀ B : M, ∃ a : M, B < a ∧ NodeAgrees K p (F a)

theorem cofinalNode_arith (hI0 : ModelsISigma 0 M S) {r K : M}
    (F : CodedWordFamily M S r) :
    ArithDefinable S (fun v : Fin 1 → M ↦ F.CofinalNode K (v 0)) := by
  have hvalid := ArithDefinable.codedSeq hI0 (ArithFunction.const r)
    (ArithFunction.const K) (ArithFunction.var (0 : Fin 1))
  have hbound : ArithDefinable S (fun v : Fin 3 → M ↦ v 1 < v 2) :=
    (ArithFunction.var 1).lt (ArithFunction.var 2)
  have hagree : ArithDefinable S (fun v : Fin 3 → M ↦ NodeAgrees K (v 0) (F (v 2))) :=
    F.nodeAgrees_arith hI0 (ArithFunction.var 0) (ArithFunction.var 2)
  exact (hvalid.and (hbound.and hagree).ex.all).congr (fun v ↦ by
    simp [CofinalNode, Fin.snoc])

def cofinalTree (hACA : ModelsACA0 M S) {r K : M}
    (F : CodedWordFamily M S r) : WordTree M S r K where
  nodes := {p | F.CofinalNode K p}
  coded := (F.cofinalNode_arith hACA.1.1.1).comprehension hACA
  valid := fun _ hp ↦ hp.1
  prefix_closed := by
    intro p q hp hq hpq
    refine ⟨hp, fun B ↦ ?_⟩
    obtain ⟨a, ha, hqa⟩ := hq.2 B
    exact ⟨a, ha, fun i hi ↦ (hpq.2 i hi).trans (hqa i (hi.trans_le hpq.1))⟩

def CofinalLimit {r : M} (F : CodedWordFamily M S r) (w : CodedWord M S r) : Prop :=
  ∀ n B : M, ∃ a : M, B < a ∧ WordAgree (F a) w n

theorem cofinalTree_hasPath_iff (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (F : CodedWordFamily M S r) (w : CodedWord M S r) :
    (F.cofinalTree hACA (K := K)).HasPath w ↔ F.CofinalLimit w := by
  constructor
  · intro hw n B
    obtain ⟨c, hc, hcof⟩ := hw n
    obtain ⟨a, ha, hagree⟩ := hcof.2 B
    rw [nodeAgrees_pair_iff hACA.1.1.1] at hagree
    exact ⟨a, ha, fun i hi ↦ (hagree i hi).symm.trans (hc.2 i hi)⟩
  · intro hcof n
    obtain ⟨c, hc⟩ := exists_wordPrefix hACA.1 hr w n
    refine ⟨c, hc, hc.isCodedSeq hACA.1.1.1, fun B ↦ ?_⟩
    obtain ⟨a, ha, hagree⟩ := hcof n B
    refine ⟨a, ha, (nodeAgrees_pair_iff hACA.1.1.1 (F a)).mpr (fun i hi ↦ ?_)⟩
    exact (hc.2 i hi).trans (hagree i hi).symm

theorem hasPath_of_cofinalLimit {r K : M}
    (F : CodedWordFamily M S r) (T : WordTree M S r K)
    {w : CodedWord M S r} (hw : F.CofinalLimit w)
    (hF : ∀ a : M, T.HasPath (F a)) : T.HasPath w := by
  intro n
  obtain ⟨a, _, hagree⟩ := hw n 0
  obtain ⟨c, hc, hcT⟩ := hF a n
  exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hagree i hi)⟩, hcT⟩

theorem cofinalTree_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (F : CodedWordFamily M S r) :
    (F.cofinalTree hACA (K := K)).UnboundedLengths := by
  intro n
  obtain ⟨g, hg, hprefix⟩ := (F.wordPrefix_arith hACA.1.1.1 (K := K) n).exists_coded_choice
    hACA (fun a ↦ exists_wordPrefix hACA.1 hr (F a) n)
  obtain ⟨c, _, hcof⟩ := modelsRT1Infty_of_modelsACA0 hACA
    (exp2 (K * n)) (exp2_pos _) g hg (fun a ↦ (hprefix a).1)
  obtain ⟨a₀, _, ha₀⟩ := hcof 0
  have hp₀ : WordPrefix K (F a₀) n c := by simpa only [ha₀] using hprefix a₀
  refine ⟨mPair n c, ⟨hp₀.isCodedSeq hACA.1.1.1, fun B ↦ ?_⟩,
    by rw [mUnpair1_mPair hACA.1.1.1]⟩
  obtain ⟨a, ha, hga⟩ := hcof (B + 1)
  have hp : WordPrefix K (F a) n c := by simpa only [hga] using hprefix a
  exact ⟨a, add_one_le_iff.mp ha, (nodeAgrees_pair_iff hACA.1.1.1 (F a)).mpr hp.2⟩

theorem exists_cofinal_limit (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (F : CodedWordFamily M S r) :
    ∃ w : CodedWord M S r, F.CofinalLimit w := by
  obtain ⟨w, hw⟩ := (F.cofinalTree hACA (K := K)).hasPath_of_unbounded hACA
    (F.cofinalTree_unbounded hACA hr)
  exact ⟨w, (F.cofinalTree_hasPath_iff hACA hr w).mp hw⟩

end CodedWordFamily

namespace ReindexAction

noncomputable def orbitFamily (A : ReindexAction M S) (hACA : ModelsACA0 M S)
    {r : M} (w : CodedWord M S r) : CodedWordFamily M S r where
  word := fun n ↦ A.act hACA n w
  arith := by
    have hw := ArithFunction.of_isCodedFun hACA.1.1.1 w.coded
    exact (hw.comp (fun _ ↦ fun v : Fin 2 → M ↦ A.idx (v 0) (v 1))
      (fun _ ↦ A.idx_arith)).congr (fun _ ↦ rfl)

theorem orbit_cofinal_invariant (A : ReindexAction M S) (hACA : ModelsACA0 M S)
    {r K : M} (hr : r ≤ exp2 K) (w : CodedWord M S r) :
    ((A.orbitFamily hACA w).cofinalTree hACA (K := K)).ForwardInvariant hACA A := by
  intro v hv t
  apply ((A.orbitFamily hACA w).cofinalTree_hasPath_iff hACA hr (A.act hACA t v)).mpr
  have hlim := ((A.orbitFamily hACA w).cofinalTree_hasPath_iff hACA hr v).mp hv
  intro n B
  obtain ⟨a, ha, hagree⟩ := hlim (A.bound t n) B
  refine ⟨t + a, ha.trans_le (le_add_self), ?_⟩
  change WordAgree (A.act hACA (t + a) w) (A.act hACA t v) n
  rw [A.act_add]
  exact A.act_agree hACA t n hagree

end ReindexAction

end BoundedHindman
