import Bounded_Hindman.DTwoBoundingPermutationDefs
import Bounded_Hindman.DTwoBoundingCodeOrder

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem IsKeyPermutation.digit_eq_of_cutoff
    (hI0 : ModelsISigma 0 M S)
    {key : M → M → M} {k w T t A B Y j : M}
    (hA : IsKeyPermutation key k w T A)
    (hB : IsKeyPermutation key k w t B)
    (hfreeze : ∀ i, i < k →
      (key i T ≤ Y → key i t = key i T) ∧
      (Y < key i T → Y < key i t))
    (hj : j < k) (hlow : key (seqAt w A j) T ≤ Y) :
    seqAt w A j = seqAt w B j := by
  by_contra hne
  obtain ⟨q, hq, hdiff, habove⟩ :=
    exists_greatest_seq_difference hI0 ⟨j, hj, hne⟩
  have hjq : j ≤ q := le_of_not_gt fun hqj ↦ hne (habove j hqj hj)
  have halow : key (seqAt w A q) T ≤ Y := by
    rcases lt_or_eq_of_le hjq with hjq | heq
    · exact (hA.descending j q hjq hq).le.trans hlow
    · simpa only [heq] using hlow
  have hafix : key (seqAt w A q) t = key (seqAt w A q) T :=
    (hfreeze _ (hA.digit_lt q hq)).1 halow
  by_cases hle : key (seqAt w A q) t ≤ key (seqAt w B q) t
  · obtain ⟨u, hu, hBu⟩ := hB.onto _ (hA.digit_lt q hq)
    have hqu : q < u := by
      rcases lt_trichotomy q u with hqu | heq | huq
      · exact hqu
      · have hb : seqAt w B q = seqAt w A q := by simpa only [← heq] using hBu
        exact False.elim (hdiff hb.symm)
      · have hstrict := hB.descending u q huq hq
        rw [hBu] at hstrict
        exact False.elim (not_lt_of_ge hle hstrict)
    have hAu : seqAt w A u = seqAt w A q := (habove u hqu hu).trans hBu
    have heq : u = q := hA.injective hu hq hAu
    exact (ne_of_lt hqu) heq.symm
  · have hlt : key (seqAt w B q) t < key (seqAt w A q) t := not_le.mp hle
    have hblow : key (seqAt w B q) T ≤ Y := by
      by_contra hnot
      have hhigh := (hfreeze _ (hB.digit_lt q hq)).2 (not_le.mp hnot)
      have halowt : key (seqAt w A q) t ≤ Y := hafix ▸ halow
      exact not_lt_of_ge (hlt.le.trans halowt) hhigh
    have hbfix : key (seqAt w B q) t = key (seqAt w B q) T :=
      (hfreeze _ (hB.digit_lt q hq)).1 hblow
    have hltT : key (seqAt w B q) T < key (seqAt w A q) T := by
      simpa only [hbfix, hafix] using hlt
    obtain ⟨u, hu, hAu⟩ := hA.onto _ (hB.digit_lt q hq)
    have hqu : q < u := by
      rcases lt_trichotomy q u with hqu | heq | huq
      · exact hqu
      · have ha : seqAt w A q = seqAt w B q := by simpa only [← heq] using hAu
        exact False.elim (hdiff ha)
      · have hstrict := hA.descending u q huq hq
        rw [hAu] at hstrict
        exact False.elim (lt_asymm hltT hstrict)
    have hBu : seqAt w B u = seqAt w B q := (habove u hqu hu).symm.trans hAu
    have heq : u = q := hB.injective hu hq hBu
    exact (ne_of_lt hqu) heq.symm

end BoundedHindman.DTwoBounding
