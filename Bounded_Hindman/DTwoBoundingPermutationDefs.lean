import Bounded_Hindman.ModelPrinciples

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure IsKeyPermutation (key : M → M → M) (k w s P : M) : Prop where
  code_lt : P < exp2 (w * k)
  digit_lt : ∀ j, j < k → seqAt w P j < k
  onto : ∀ i, i < k → ∃ j, j < k ∧ seqAt w P j = i
  descending : ∀ j l, j < l → l < k →
    key (seqAt w P l) s < key (seqAt w P j) s

theorem IsKeyPermutation.injective {key : M → M → M} {k w s P : M}
    (h : IsKeyPermutation key k w s P) {i j : M}
    (hi : i < k) (hj : j < k) (hij : seqAt w P i = seqAt w P j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hc := h.descending i j hlt hj
    rw [hij] at hc
    exact False.elim (lt_irrefl _ hc)
  · exact heq
  · have hc := h.descending j i hgt hi
    rw [hij] at hc
    exact False.elim (lt_irrefl _ hc)

end BoundedHindman.DTwoBounding
