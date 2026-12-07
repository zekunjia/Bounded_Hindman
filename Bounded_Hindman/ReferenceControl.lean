import Bounded_Hindman.ClosedRelations
import Bounded_Hindman.CodedJoinings

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace WordTree

theorem pairNear_of_agree (hACA : ModelsACA0 M S) {r K s : M} (hr0 : 0 < r)
    (R : WordTree M S r K) {x y : CodedWord M S r}
    (hdiag : R.HasPath (CodedWord.pair hACA hr0 x x)) (hxy : WordAgree x y s) :
    R.PairNear hACA s (CodedWord.pair hACA hr0 x y) := by
  refine ⟨CodedWord.pair hACA hr0 x x, hdiag, ?_, ?_⟩
  · simp only [CodedWord.row_pair_zero]
    exact WordAgree.refl _ _
  · simpa only [CodedWord.row_pair_one] using hxy

theorem pairNear_symm (hACA : ModelsACA0 M S) {r K s : M} (hr0 : 0 < r)
    (R : WordTree M S r K)
    (hpad : ∀ z : CodedWord M S r, R.HasPath z → z.PairPadded)
    (hsym : ∀ x y : CodedWord M S r, R.HasPath (CodedWord.pair hACA hr0 x y) →
      R.HasPath (CodedWord.pair hACA hr0 y x))
    {x y : CodedWord M S r} (h : R.PairNear hACA s (CodedWord.pair hACA hr0 x y)) :
    R.PairNear hACA s (CodedWord.pair hACA hr0 y x) := by
  obtain ⟨z, hz, h0, h1⟩ := h
  have hzpair : R.HasPath (CodedWord.pair hACA hr0 (z.row hACA 0) (z.row hACA 1)) :=
    (CodedWord.pair_rows hACA hr0 z (hpad z hz)).symm ▸ hz
  refine ⟨CodedWord.pair hACA hr0 (z.row hACA 1) (z.row hACA 0),
    hsym _ _ hzpair, ?_, ?_⟩
  · simpa only [CodedWord.row_pair_zero, CodedWord.row_pair_one] using h1
  · simpa only [CodedWord.row_pair_zero, CodedWord.row_pair_one] using h0

end WordTree

def ReferenceControl (hACA : ModelsACA0 M S) {r K : M} (hr0 : 0 < r)
    (D : ReindexAction M S) (T R : WordTree M S r K) (t : M → M) : Prop :=
  ∀ s : M, ∀ w v : CodedWord M S r, T.HasPath w → T.HasPath v → ∀ n : M,
    WordAgree (D.act hACA n w) w (t s) →
      R.PairNear hACA s (CodedWord.pair hACA hr0 v (D.act hACA n v))

namespace ReferenceControl

theorem exists_of_moduli (hACA : ModelsACA0 M S) {r K : M} (hr0 : 0 < r)
    (D : ReindexAction M S) (T R : WordTree M S r K)
    (hinv : T.ForwardInvariant hACA D) (hdense : T.DenseOrbits hACA D)
    (hpad : ∀ z : CodedWord M S r, R.HasPath z → z.PairPadded)
    (hdiag : ∀ x : CodedWord M S r, T.HasPath x →
      R.HasPath (CodedWord.pair hACA hr0 x x))
    (hsym : ∀ x y : CodedWord M S r, R.HasPath (CodedWord.pair hACA hr0 x y) →
      R.HasPath (CodedWord.pair hACA hr0 y x))
    (ell e : M → M) (hell : IsCodedFun M S ell) (he : IsCodedFun M S e)
    (hege : ∀ s : M, s ≤ e s)
    (htriple : ∀ s : M, ∀ x y z u : CodedWord M S r,
      T.HasPath x → T.HasPath y → T.HasPath z → T.HasPath u →
      R.PairNear hACA (ell s) (CodedWord.pair hACA hr0 x y) →
      R.PairNear hACA (ell s) (CodedWord.pair hACA hr0 y z) →
      R.PairNear hACA (ell s) (CodedWord.pair hACA hr0 z u) →
      R.PairNear hACA s (CodedWord.pair hACA hr0 x u))
    (hshift : ∀ s n : M, ∀ x y : CodedWord M S r, T.HasPath x → T.HasPath y →
      R.PairNear hACA (e s) (CodedWord.pair hACA hr0 x y) →
      R.PairNear hACA s (CodedWord.pair hACA hr0 (D.act hACA n x) (D.act hACA n y))) :
    ∃ t : M → M, IsCodedFun M S t ∧ ReferenceControl hACA hr0 D T R t := by
  let t := fun s ↦ e (ell s)
  have ht : IsCodedFun M S t := by
    have helf := ArithFunction.of_isCodedFun hACA.1.1.1 hell
    have hef := ArithFunction.of_isCodedFun hACA.1.1.1 he
    exact ((hef.comp (fun _ ↦ fun v : Fin 1 → M ↦ ell (v 0))
      (fun _ ↦ helf)).congr (fun _ ↦ rfl)).isCodedFun hACA
  refine ⟨t, ht, fun s w v hw hv n hreturn ↦ ?_⟩
  have hnw := hinv w hw n
  have hnv := hinv v hv n
  have hnearReturn := R.pairNear_of_agree hACA hr0 (hdiag w hw) hreturn.symm
  obtain ⟨k, hk⟩ := hdense w hw v hv (t s)
  have hkw := hinv w hw k
  have hnearApprox := R.pairNear_of_agree hACA hr0 (hdiag v hv) hk.symm
  have hfirst := R.pairNear_mono hACA (hege (ell s)) hnearApprox
  have hsecond := hshift (ell s) k w (D.act hACA n w) hw hnw hnearReturn
  have hthird' := hshift (ell s) n v (D.act hACA k w) hv hkw hnearApprox
  have hcomm : D.act hACA n (D.act hACA k w) = D.act hACA k (D.act hACA n w) := by
    rw [← D.act_add, ← D.act_add, add_comm n k]
  rw [hcomm] at hthird'
  have hthird := R.pairNear_symm hACA hr0 hpad hsym hthird'
  exact htriple s v (D.act hACA k w) (D.act hACA k (D.act hACA n w)) (D.act hACA n v)
    hv hkw (hinv _ hnw k) hnv hfirst hsecond hthird

end ReferenceControl

end BoundedHindman
