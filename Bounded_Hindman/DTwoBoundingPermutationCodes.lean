import Bounded_Hindman.DTwoBoundingPermutationDefs

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def seqEqualFormula {m k : ℕ} (w c i d j : L2Term m) : L2Formula m k :=
  .bdExLt (.exp2 w) (.and
    (seqAtEqFormula w.lift c.lift i.lift (.var (Fin.last m)))
    (seqAtEqFormula w.lift d.lift j.lift (.var (Fin.last m))))

theorem isSigma0_seqEqualFormula {m k : ℕ} (w c i d j : L2Term m) :
    (seqEqualFormula w c i d j : L2Formula m k).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _))

theorem holds_seqEqualFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (w c i d j : L2Term m) (v : Fin m → M) (P : Fin k → Set M) :
    (seqEqualFormula w c i d j).Holds v P ↔
      seqAt (w.eval v) (c.eval v) (i.eval v) = seqAt (w.eval v) (d.eval v) (j.eval v) := by
  simp only [seqEqualFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqAtEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_lift,
    L2Term.eval_var, Fin.snoc_last]
  exact ⟨fun ⟨_, _, h, h'⟩ ↦ h.trans h'.symm,
    fun h ↦ ⟨_, seqAt_lt hI0 _ _ _, rfl, h.symm⟩⟩

def codeInclusionFormula {m k : ℕ} (w c d n : L2Term m) : L2Formula m k :=
  .bdAllLt n (.bdExLt n.lift (seqEqualFormula w.lift.lift c.lift.lift
    (.var (Fin.last m).castSucc) d.lift.lift (.var (Fin.last (m + 1)))))

theorem isSigma0_codeInclusionFormula {m k : ℕ} (w c d n : L2Term m) :
    (codeInclusionFormula w c d n : L2Formula m k).IsSigma0 :=
  .bdAllLt _ (.bdExLt _ (isSigma0_seqEqualFormula _ _ _ _ _))

theorem holds_codeInclusionFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (w c d n : L2Term m) (v : Fin m → M) (P : Fin k → Set M) :
    (codeInclusionFormula w c d n).Holds v P ↔
      ∀ i < n.eval v, ∃ j < n.eval v,
        seqAt (w.eval v) (c.eval v) i = seqAt (w.eval v) (d.eval v) j := by
  simp only [codeInclusionFormula, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    holds_seqEqualFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]

def codeInjectiveFormula {m k : ℕ} (w c n : L2Term m) : L2Formula m k :=
  .bdAllLt n (.bdAllLt n.lift (.imp
    (seqEqualFormula w.lift.lift c.lift.lift (.var (Fin.last m).castSucc)
      c.lift.lift (.var (Fin.last (m + 1))))
    (.eq (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1))))))

theorem isSigma0_codeInjectiveFormula {m k : ℕ} (w c n : L2Term m) :
    (codeInjectiveFormula w c n : L2Formula m k).IsSigma0 :=
  .bdAllLt _ (.bdAllLt _ (.imp (isSigma0_seqEqualFormula _ _ _ _ _) (.eq _ _)))

theorem holds_codeInjectiveFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (w c n : L2Term m) (v : Fin m → M) (P : Fin k → Set M) :
    (codeInjectiveFormula w c n).Holds v P ↔
      ∀ i < n.eval v, ∀ j < n.eval v,
        seqAt (w.eval v) (c.eval v) i = seqAt (w.eval v) (c.eval v) j → i = j := by
  simp only [codeInjectiveFormula, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
    L2Formula.holds_eq, holds_seqEqualFormula_iff hI0, L2Term.eval_lift,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]

structure IsKeyCodePermutation (w c n d : M) : Prop where
  code_lt : d < exp2 (w * n)
  range_mem : ∀ j, j < n → ∃ i, i < n ∧ seqAt w d j = seqAt w c i
  range_cover : ∀ i, i < n → ∃ j, j < n ∧ seqAt w c i = seqAt w d j
  injective : ∀ i, i < n → ∀ j, j < n → seqAt w d i = seqAt w d j → i = j

def keyCodePermutationFormula {m k : ℕ} (w c n d : L2Term m) : L2Formula m k :=
  .and (.lt d (.exp2 (.mul w n)))
    (.and (codeInclusionFormula w d c n)
      (.and (codeInclusionFormula w c d n) (codeInjectiveFormula w d n)))

theorem isSigma0_keyCodePermutationFormula {m k : ℕ} (w c n d : L2Term m) :
    (keyCodePermutationFormula w c n d : L2Formula m k).IsSigma0 :=
  .and (.lt _ _) (.and (isSigma0_codeInclusionFormula _ _ _ _)
    (.and (isSigma0_codeInclusionFormula _ _ _ _) (isSigma0_codeInjectiveFormula _ _ _)))

theorem holds_keyCodePermutationFormula_iff (hI0 : ModelsISigma 0 M S)
    {m k : ℕ} (w c n d : L2Term m) (v : Fin m → M) (P : Fin k → Set M) :
    (keyCodePermutationFormula w c n d).Holds v P ↔
      IsKeyCodePermutation (w.eval v) (c.eval v) (n.eval v) (d.eval v) := by
  simp only [keyCodePermutationFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Term.eval_exp2, L2Term.eval_mul, holds_codeInclusionFormula_iff hI0,
    holds_codeInjectiveFormula_iff hI0]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩,
    fun h ↦ ⟨h.code_lt, h.range_mem, h.range_cover, h.injective⟩⟩

theorem exists_least_keyCodePermutation (hI0 : ModelsISigma 0 M S)
    (w c n : M) (hc : c < exp2 (w * n))
    (hinj : ∀ i < n, ∀ j < n, seqAt w c i = seqAt w c j → i = j) :
    ∃ d : M, IsKeyCodePermutation w c n d ∧
      ∀ e < d, ¬ IsKeyCodePermutation w c n e := by
  let φ : L2Formula 4 0 := keyCodePermutationFormula (.var 0) (.var 1) (.var 2) (.var 3)
  have hev (d : M) : φ.Holds (Fin.snoc ![w,c,n] d) Fin.elim0 ↔
      IsKeyCodePermutation w c n d :=
    holds_keyCodePermutationFormula_iff hI0 _ _ _ _ _ _
  have hid : IsKeyCodePermutation w c n c :=
    ⟨hc, fun i hi ↦ ⟨i, hi, rfl⟩, fun i hi ↦ ⟨i, hi, rfl⟩, hinj⟩
  obtain ⟨d, hd, hmin⟩ := exists_least_sigma0 hI0 φ
    (isSigma0_keyCodePermutationFormula _ _ _ _) ![w,c,n] Fin.elim0
    (fun j ↦ Fin.elim0 j) ⟨c, (hev c).mpr hid⟩
  exact ⟨d, (hev d).mp hd, fun e he hp ↦ hmin e he ((hev e).mpr hp)⟩

theorem exists_label_permutation (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) (k w s V C D : M)
    (hkw : k ≤ exp2 w) (hC : ∀ i < k, seqAt V C i = key i s)
    (hinj : ∀ i < k, ∀ j < k, key i s = key j s → i = j)
    (hD : IsKeyCodePermutation V C k D)
    (hdesc : ∀ j l, j < l → l < k → seqAt V D l < seqAt V D j) :
    ∃ P : M, IsKeyPermutation key k w s P := by
  let φ : L2Formula 6 0 := .and (.lt (.var 5) (.var 3))
    (seqEqualFormula (.var 0) (.var 2) (.var 4) (.var 1) (.var 5))
  have hφ : φ.IsSigma0 := .and (.lt _ _) (isSigma0_seqEqualFormula _ _ _ _ _)
  have hev (j i : M) : φ.Holds (Fin.snoc (Fin.snoc ![V,C,D,k] j) i) Fin.elim0 ↔
      i < k ∧ seqAt V D j = seqAt V C i := by
    simp only [φ, L2Formula.holds_and, L2Formula.holds_lt,
      holds_seqEqualFormula_iff hI0, L2Term.eval_var]
    rfl
  obtain ⟨P, hP, hget⟩ := exists_seq_code_of_isigma0 hI0 φ hφ ![V,C,D,k]
    Fin.elim0 (fun j ↦ Fin.elim0 j) w k (by
      intro j hj
      obtain ⟨i, hi, hji⟩ := hD.range_mem j hj
      exact ⟨i, hi.trans_le hkw, (hev j i).mpr ⟨hi, hji⟩⟩)
  have hget' (j : M) (hj : j < k) : seqAt w P j < k ∧
      seqAt V D j = key (seqAt w P j) s := by
    have h := (hev j _).mp (hget j hj)
    exact ⟨h.1, h.2.trans (hC _ h.1)⟩
  refine ⟨P, hP, fun j hj ↦ (hget' j hj).1, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hji⟩ := hD.range_cover i hi
    refine ⟨j, hj, hinj _ (hget' j hj).1 i hi ?_⟩
    exact (hget' j hj).2.symm.trans (hji.symm.trans (hC i hi))
  · intro j l hjl hl
    rw [← (hget' l hl).2, ← (hget' j (hjl.trans hl)).2]
    exact hdesc j l hjl hl

end BoundedHindman.DTwoBounding
