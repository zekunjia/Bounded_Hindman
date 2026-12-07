import Bounded_Hindman.DTwoBoundingPermutationCodes
import Bounded_Hindman.DTwoBoundingCodeOrder
import Bounded_Hindman.DTwoKeyFormula

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem keyCodePermutation_swap (hI0 : ModelsISigma 0 M S)
    {w c k d p q : M} (h : IsKeyCodePermutation w c k d)
    (hp : p < k) (hq : q < k) :
    ∃ e : M, IsKeyCodePermutation w c k e ∧
      ∀ i < k, seqAt w e i =
        if i = p then seqAt w d q else if i = q then seqAt w d p else seqAt w d i := by
  classical
  obtain ⟨e, he, hget⟩ := exists_seqCode_swap hI0 w k d p q
  have hswap (i : M) (hi : i < k) : Equiv.swap p q i < k := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hget' (i : M) (hi : i < k) :
      seqAt w e i = seqAt w d (Equiv.swap p q i) := by
    rw [hget i hi, Equiv.swap_apply_def]
    split_ifs <;> rfl
  refine ⟨e, ⟨he, ?_, ?_, ?_⟩, hget⟩
  · intro j hj
    obtain ⟨i, hi, hji⟩ := h.range_mem (Equiv.swap p q j) (hswap j hj)
    exact ⟨i, hi, (hget' j hj).trans hji⟩
  · intro i hi
    obtain ⟨l, hl, hil⟩ := h.range_cover i hi
    refine ⟨Equiv.swap p q l, hswap l hl, hil.trans ?_⟩
    simpa only [Equiv.swap_apply_self] using (hget' (Equiv.swap p q l) (hswap l hl)).symm
  · intro i hi j hj heq
    apply (Equiv.swap p q).injective
    exact h.injective _ (hswap i hi) _ (hswap j hj)
      ((hget' i hi).symm.trans (heq.trans (hget' j hj)))

theorem least_keyCodePermutation_descending (hI0 : ModelsISigma 0 M S)
    {w c k d : M} (h : IsKeyCodePermutation w c k d)
    (hmin : ∀ e < d, ¬ IsKeyCodePermutation w c k e) :
    ∀ j l, j < l → l < k → seqAt w d l < seqAt w d j := by
  intro j l hjl hl
  have hj := hjl.trans hl
  by_contra hn
  have hle : seqAt w d j ≤ seqAt w d l := not_lt.mp hn
  have hne : seqAt w d j ≠ seqAt w d l := fun heq ↦
    (ne_of_lt hjl) (h.injective j hj l hl heq)
  have hlt : seqAt w d j < seqAt w d l := lt_of_le_of_ne hle hne
  obtain ⟨e, he, hget⟩ := keyCodePermutation_swap hI0 h hj hl
  have he_lt : e < d := seqCode_lt_of_greatest_difference hI0 he.code_lt h.code_lt hl
    (by simpa only [hget l hl, ne_of_gt hjl, ite_false, ite_true] using hlt)
    (by
      intro i hli hik
      rw [hget i hik]
      simp only [ne_of_gt (hjl.trans hli), ne_of_gt hli, ite_false])
  exact hmin e he_lt he

theorem exists_key_permutation (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) (k w s V C : M)
    (hkw : k ≤ exp2 w) (hCbound : C < exp2 (V * k))
    (hC : ∀ i < k, seqAt V C i = key i s)
    (hinj : ∀ i < k, ∀ j < k, key i s = key j s → i = j) :
    ∃ P : M, IsKeyPermutation key k w s P := by
  have hCinj : ∀ i < k, ∀ j < k, seqAt V C i = seqAt V C j → i = j := by
    intro i hi j hj heq
    exact hinj i hi j hj ((hC i hi).symm.trans (heq.trans (hC j hj)))
  obtain ⟨D, hD, hmin⟩ := exists_least_keyCodePermutation hI0 V C k hCbound hCinj
  exact exists_label_permutation hI0 key k w s V C D hkw hC hinj hD
    (least_keyCodePermutation_descending hI0 hD hmin)

theorem exists_key_permutation_of_approximation (hRCA : ModelsRCA0 M S)
    {k : M} (D : BoundedKeyApproximation M S k) (s : M) :
    ∃ P : M, IsKeyPermutation D.key k k s P := by
  obtain ⟨V, C, hCbound, hC⟩ := exists_key_code hRCA D s
  exact exists_key_permutation hRCA.1.1 D.key k k s V C (lt_exp2 k).le hCbound hC
    (fun i hi j hj ↦ D.injective_i s i j hi hj)

end BoundedHindman.DTwoBounding
