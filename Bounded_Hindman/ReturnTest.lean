import Bounded_Hindman.ReindexDynamics
import Bounded_Hindman.TernaryLow

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

/-- A single invariant entourage test with arbitrary internal precision. -/
structure ReturnTest (hACA : ModelsACA0 M S) (T : WordTree M S 3 2) where
  near : M → CodedWord M S 3 → CodedWord M S 3 → Prop
  close : ∀ k : M, ∃ l : M, ∀ x y, T.HasPath x → T.HasPath y → WordAgree x y l → near k x y
  symm : ∀ {k x y}, T.HasPath x → T.HasPath y → near k x y → near k y x
  comp : ∀ k : M, ∃ l : M, ∀ x y z, T.HasPath x → T.HasPath y → T.HasPath z →
    near l x y → near l y z → near k x z
  shift : ∀ k : M, ∃ l : M, ∀ x y, T.HasPath x → T.HasPath y → near l x y →
    ∀ n : M, near k (ReindexAction.oneSidedShift.act hACA n x)
      (ReindexAction.oneSidedShift.act hACA n y)

/-- Indistinguishability by all such tests. No set of equivalence classes
is constructed in the model. -/
def ReturnEq (hACA : ModelsACA0 M S) (T : WordTree M S 3 2)
    (x y : CodedWord M S 3) : Prop :=
  ∀ d : ReturnTest hACA T, ∀ k : M, d.near k x y

open ExpArith ReindexAction

theorem three_width : (3 : M) ≤ exp2 2 := by
  convert ExpArith.add_one_le_iff.mpr (lt_exp2 (2 : M)) using 1
  norm_num

variable {T : WordTree M S 3 2} {x y z : CodedWord M S 3}

theorem ReturnEq.refl (h : ModelsACA0 M S) (hx : T.HasPath x) : ReturnEq h T x x := by
  intro d k
  obtain ⟨l, hl⟩ := d.close k
  exact hl x x hx hx (.refl x l)

theorem ReturnEq.symm (h : ModelsACA0 M S) (hx : T.HasPath x) (hy : T.HasPath y)
    (he : ReturnEq h T x y) : ReturnEq h T y x :=
  fun d k => d.symm hx hy (he d k)

theorem ReturnEq.trans (h : ModelsACA0 M S) (hx : T.HasPath x) (hy : T.HasPath y)
    (hz : T.HasPath z) (he : ReturnEq h T x y) (hf : ReturnEq h T y z) :
    ReturnEq h T x z := by
  intro d k
  obtain ⟨l, hl⟩ := d.comp k
  exact hl x y z hx hy hz (he d l) (hf d l)

theorem ReturnTest.displacement {h : ModelsACA0 M S} (d : ReturnTest h T)
    (hinv : T.ForwardInvariant h oneSidedShift) (hdense : T.DenseOrbits h oneSidedShift)
    (k : M) : ∃ l : M, ∀ x y, T.HasPath x → T.HasPath y → ∀ n : M,
        d.near l x (oneSidedShift.act h n x) → d.near k y (oneSidedShift.act h n y) := by
  obtain ⟨b, hb⟩ := d.comp k
  obtain ⟨a, ha⟩ := d.comp b
  obtain ⟨l, hl⟩ := d.shift a
  obtain ⟨u, hu⟩ := d.close a
  obtain ⟨v, hv⟩ := d.close b
  refine ⟨l, ?_⟩
  intro x y hx hy n he
  obtain ⟨t, ht⟩ := hdense x hx y hy (max v (oneSidedShift.bound n u))
  refine hb _ _ _ hy (hinv _ hx t) (hinv _ hy n)
    (hv _ _ hy (hinv _ hx t) (ht.mono (le_max_left ..)).symm) ?_
  refine ha _ _ _ (hinv _ hx t) (hinv _ (hinv _ hx t) n) (hinv _ hy n) ?_
    (hu _ _ (hinv _ (hinv _ hx t) n) (hinv _ hy n)
      (oneSidedShift.act_agree h n u (ht.mono (le_max_right ..))))
  rw [← oneSidedShift.act_add, add_comm n t, oneSidedShift.act_add]
  exact hl _ _ hx (hinv _ hx n) he t

theorem ReturnEq.shift (h : ModelsACA0 M S)
    (hx : T.HasPath x) (hy : T.HasPath y) (he : ReturnEq h T x y) (n : M) :
    ReturnEq h T (oneSidedShift.act h n x) (oneSidedShift.act h n y) := by
  intro d k
  obtain ⟨l, hl⟩ := d.shift k
  exact hl x y hx hy (he d l) n

theorem ReturnEq.limit (h : ModelsACA0 M S) (hx : T.HasPath x) (hy : T.HasPath y)
    (he : ∀ l : M, ∃ u v, T.HasPath u ∧ T.HasPath v ∧ ReturnEq h T u v ∧
      WordAgree u x l ∧ WordAgree v y l) : ReturnEq h T x y := by
  intro d k
  obtain ⟨a, ha⟩ := d.comp k
  obtain ⟨b, hb⟩ := d.comp a
  obtain ⟨l, hl⟩ := d.close a
  obtain ⟨m, hm⟩ := d.close b
  obtain ⟨u,v,hu,hv,huv,hux,hvy⟩ := he (max l m)
  exact ha _ _ _ hx hu hy (hl _ _ hx hu (hux.mono (le_max_left ..)).symm)
    (hb _ _ _ hu hv hy (huv d b) (hm _ _ hv hy (hvy.mono (le_max_right ..))))

end BoundedHindman
