import Bounded_Hindman.CodedImages

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace WordTreeFamily

def const (hACA : ModelsACA0 M S) {r K : M} (T : WordTree M S r K) :
    WordTreeFamily M S r K where
  tree := fun _ ↦ T
  coded := ((ArithFunction.mUnpair2 hACA.1.1.1
    (ArithFunction.var (0 : Fin 1))).mem T.coded).comprehension hACA

noncomputable def reindex (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (f : M → M) (hf : IsCodedFun M S f) :
    WordTreeFamily M S r K where
  tree := fun a ↦ F (f a)
  coded := by
    have hfst := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hsnd := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hval := (ArithFunction.of_isCodedFun hACA.1.1.1 hf).comp
      (fun _ ↦ fun v : Fin 1 → M ↦ mUnpair1 (v 0)) (fun _ ↦ hfst)
    exact (F.member_definable hACA.1.1.1 hval hsnd).comprehension hACA

noncomputable def cylinders (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (p : M → M)
    (hp : ArithFunction S (fun v : Fin 1 → M ↦ p (v 0))) : WordTreeFamily M S r K where
  tree := fun i ↦ T.cylinder hACA (p i)
  coded := by
    have hfst := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hsnd := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hval := hp.comp (fun _ ↦ fun v : Fin 1 → M ↦ mUnpair1 (v 0)) (fun _ ↦ hfst)
    exact ((hsnd.mem T.coded).and
      (ArithDefinable.nodeCompatible hACA.1.1.1 (ArithFunction.const K) hval hsnd)).comprehension hACA

end WordTreeFamily

structure CodedReindexFamily (M : Type*) [ExpArith M] (S : Set (Set M)) where
  map : M → CodedReindexMap M S
  arith : ArithFunction S (fun v : Fin 2 → M ↦ (map (v 0)).idx (v 1))

instance : CoeFun (CodedReindexFamily M S) (fun _ ↦ M → CodedReindexMap M S) :=
  ⟨CodedReindexFamily.map⟩

namespace CodedReindexFamily

def const (P : CodedReindexMap M S) : CodedReindexFamily M S where
  map := fun _ ↦ P
  arith := P.idx_arith.reindex (fun _ ↦ 1)

def ofAction (D : ReindexAction M S) : CodedReindexFamily M S where
  map := D.atTime
  arith := D.idx_arith

theorem preimageNode_arith (P : CodedReindexFamily M S)
    (hI0 : ModelsISigma 0 M S) {r K : M} (F : WordTreeFamily M S r K) :
    ArithDefinable S (fun v : Fin 3 → M ↦ (P (v 0)).PreimageNode (F (v 0)) (v 1) (v 2)) := by
  have hi : ArithFunction S (fun v : Fin 4 → M ↦ (P (v 0)).idx (v 3)) :=
    P.arith.reindex ![0, 3]
  have hplen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hqlen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 2)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 2)
  have hpcode : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)
  have hqcode : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair2 (v 2)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 2)
  have heq := (ArithFunction.seqAt hI0 (ArithFunction.const K) hqcode hi).eq
    (ArithFunction.seqAt hI0 (ArithFunction.const K) hpcode (ArithFunction.var 3))
  have hall := (((ArithFunction.var 3).lt hplen).imp ((hi.lt hqlen).imp heq)).all
  exact ((F.member_definable hI0 (ArithFunction.var (0 : Fin 3)) (ArithFunction.var 2)).and hall).congr
    (fun v ↦ by simp [CodedReindexMap.PreimageNode, Fin.snoc]; intro _; rfl)

theorem imageNode_arith (P : CodedReindexFamily M S)
    (hI0 : ModelsISigma 0 M S) {r K : M} (F : WordTreeFamily M S r K) :
    ArithDefinable S (fun v : Fin 2 → M ↦ (P (v 0)).ImageNode (F (v 0)) (v 1)) := by
  have hvalid := ArithDefinable.codedSeq hI0 (ArithFunction.const r)
    (ArithFunction.const K) (ArithFunction.var (1 : Fin 2))
  have hpre := (P.preimageNode_arith hI0 F).reindex ![(0 : Fin 4), 1, 3]
  have hlen := (ArithFunction.var (2 : Fin 4)).le
    (ArithFunction.mUnpair1 hI0 (ArithFunction.var 3))
  exact (hvalid.and (hpre.and hlen).ex.all).congr
    (fun v ↦ by simp [CodedReindexMap.ImageNode, Fin.snoc])

noncomputable def imageFamily (P : CodedReindexFamily M S)
    (hACA : ModelsACA0 M S) {r K : M} (F : WordTreeFamily M S r K) :
    WordTreeFamily M S r K where
  tree := fun a ↦ (P a).imageTree hACA (F a)
  coded := by
    have hfst := ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have hsnd := ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var (0 : Fin 1))
    have h := (P.imageNode_arith hACA.1.1.1 F).comp
      ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0)), (fun v : Fin 1 → M ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact hfst; exact hsnd)
    exact h.comprehension hACA

end CodedReindexFamily

end BoundedHindman
