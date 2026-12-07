import Bounded_Hindman.ArithmeticClosure

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem seqCode_lt_of_greatest_difference (hI0 : ModelsISigma 0 M S)
    {W k c d j : M} (hc : c < exp2 (W * k)) (hd : d < exp2 (W * k))
    (hj : j < k) (hDigit : seqAt W c j < seqAt W d j)
    (hAbove : ∀ i : M, j < i → i < k → seqAt W c i = seqAt W d i) : c < d := by
  let φ : L2Formula 6 0 :=
    .imp (.and (.le (.var 5) (.var 4)) (.lt (.var 1) (.var 5)))
      (.bdExLt (.exp2 (.mul (.var 0) (.var 5)))
        (.bdExLt (.exp2 (.mul (.var 0) (.var 5)))
          (.and (seqPrefixEqFormula (.var 0) (.var 2) (.var 5) (.var 6))
            (.and (seqPrefixEqFormula (.var 0) (.var 3) (.var 5) (.var 7))
              (.lt (.var 6) (.var 7))))))
  have hφ : φ.IsSigma0 := .imp (.and (.le _ _) (.lt _ _))
    (.bdExLt _ (.bdExLt _ (.and (isSigma0_seqPrefixEqFormula _ _ _ _)
      (.and (isSigma0_seqPrefixEqFormula _ _ _ _) (.lt _ _)))))
  let v : Fin 5 → M := ![W,j,c,d,k]
  have hev (t : M) : φ.Holds (Fin.snoc v t) Fin.elim0 ↔
      (t ≤ k ∧ j < t → seqPrefix W c t < seqPrefix W d t) := by
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_and, L2Formula.holds_le,
      L2Formula.holds_lt, L2Formula.holds_bdExLt, holds_seqPrefixEqFormula_iff hI0,
      L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_var]
    change ((t ≤ k ∧ j < t) → ∃ u < exp2 (W * t), ∃ z < exp2 (W * t),
      seqPrefix W c t = u ∧ seqPrefix W d t = z ∧ u < z) ↔ _
    constructor
    · intro h ht
      obtain ⟨u, _, z, _, hu, hz, huz⟩ := h ht
      simpa only [hu, hz] using huz
    · intro h ht
      exact ⟨seqPrefix W c t, seqPrefix_lt hI0 _ _ _,
        seqPrefix W d t, seqPrefix_lt hI0 _ _ _, rfl, rfl, h ht⟩
  have hbase : φ.Holds (Fin.snoc v 0) Fin.elim0 :=
    (hev 0).mpr (fun h ↦ False.elim ((not_lt_of_ge zero_le) h.2))
  have hstep : ∀ t : M, φ.Holds (Fin.snoc v t) Fin.elim0 →
      φ.Holds (Fin.snoc v (t+1)) Fin.elim0 := by
    intro t ht
    apply (hev (t+1)).mpr
    intro htj
    have htk : t < k := ExpArith.add_one_le_iff.mp htj.1
    have hjt : j ≤ t := ExpArith.lt_add_one_iff.mp htj.2
    rw [seqPrefix_append hI0, seqPrefix_append hI0]
    rcases lt_or_eq_of_le hjt with hjt | rfl
    · rw [hAbove t hjt htk]
      simpa only [add_comm] using
        _root_.add_lt_add_right ((hev t).mp ht ⟨le_of_lt htk, hjt⟩)
          (exp2 (W*t) * seqAt W d t)
    · have hsucc : seqAt W c j + 1 ≤ seqAt W d j := ExpArith.add_one_le_iff.mpr hDigit
      calc
        seqPrefix W c j + exp2 (W*j) * seqAt W c j
            < exp2 (W*j) + exp2 (W*j) * seqAt W c j :=
          by simpa only [add_comm] using
            _root_.add_lt_add_right (seqPrefix_lt hI0 W c j) (exp2 (W*j) * seqAt W c j)
        _ = exp2 (W*j) * (seqAt W c j + 1) := by ring
        _ ≤ exp2 (W*j) * seqAt W d j := mul_le_mul_of_nonneg_left hsucc zero_le
        _ ≤ seqPrefix W d j + exp2 (W*j) * seqAt W d j := le_add_self
  have hres := (hev k).mp (hI0 φ hφ v Fin.elim0 (fun j ↦ j.elim0) hbase hstep k) ⟨le_rfl,hj⟩
  simpa only [seqPrefix_eq_self hc, seqPrefix_eq_self hd] using hres

theorem exists_greatest_seq_difference (hI0 : ModelsISigma 0 M S)
    {W k c d : M} (hex : ∃ i < k, seqAt W c i ≠ seqAt W d i) :
    ∃ j < k, seqAt W c j ≠ seqAt W d j ∧
      ∀ i : M, j < i → i < k → seqAt W c i = seqAt W d i := by
  let φ : L2Formula 4 0 := .bdExLt (.exp2 (.var 0))
    (.bdExLt (.exp2 (.var 0))
      (.and (seqAtEqFormula (.var 0) (.var 1) (.var 3) (.var 4))
        (.and (seqAtEqFormula (.var 0) (.var 2) (.var 3) (.var 5))
          (.not (.eq (.var 4) (.var 5))))))
  have hφ : φ.IsSigma0 := .bdExLt _ (.bdExLt _
    (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (.not (.eq _ _)))))
  have hev (i : M) : φ.Holds (Fin.snoc ![W,c,d] i) Fin.elim0 ↔
      seqAt W c i ≠ seqAt W d i := by
    simp only [φ, L2Formula.holds_bdExLt, L2Formula.holds_and,
      holds_seqAtEqFormula_iff hI0, L2Formula.holds_not, L2Formula.holds_eq,
      L2Term.eval_exp2, L2Term.eval_var]
    change (∃ u < exp2 W, ∃ v < exp2 W,
      seqAt W c i = u ∧ seqAt W d i = v ∧ u ≠ v) ↔ _
    constructor
    · rintro ⟨u, _, v, _, hu, hv, hne⟩
      simpa only [hu,hv] using hne
    · intro hne
      exact ⟨seqAt W c i, seqAt_lt hI0 _ _ _, seqAt W d i, seqAt_lt hI0 _ _ _,
        rfl,rfl,hne⟩
  obtain ⟨i, hik, hi⟩ := hex
  obtain ⟨j, hjk, hj, hmax⟩ := exists_greatest_sigma0 hI0 φ hφ ![W,c,d]
    Fin.elim0 (fun j ↦ j.elim0) k ⟨i,hik,(hev i).mpr hi⟩
  refine ⟨j,hjk,(hev j).mp hj,fun i hji hik ↦ ?_⟩
  by_contra hne
  exact hmax i hik hji ((hev i).mpr hne)

theorem exists_seqCode_swap (hI0 : ModelsISigma 0 M S) (W k c p q : M) :
    ∃ d < exp2 (W*k), ∀ i < k,
      seqAt W d i = if i = p then seqAt W c q
        else if i = q then seqAt W c p else seqAt W c i := by
  let φ : L2Formula 6 0 :=
    .or (.and (.eq (.var 4) (.var 2))
      (seqAtEqFormula (.var 0) (.var 1) (.var 3) (.var 5)))
      (.or (.and (.not (.eq (.var 4) (.var 2)))
        (.and (.eq (.var 4) (.var 3))
          (seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 5))))
        (.and (.not (.eq (.var 4) (.var 2)))
          (.and (.not (.eq (.var 4) (.var 3)))
            (seqAtEqFormula (.var 0) (.var 1) (.var 4) (.var 5)))))
  have hφ : φ.IsSigma0 :=
    .or (.and (.eq _ _) (isSigma0_seqAtEqFormula _ _ _ _))
      (.or (.and (.not (.eq _ _)) (.and (.eq _ _) (isSigma0_seqAtEqFormula _ _ _ _)))
        (.and (.not (.eq _ _)) (.and (.not (.eq _ _)) (isSigma0_seqAtEqFormula _ _ _ _))))
  have hev (i z : M) :
      φ.Holds (Fin.snoc (Fin.snoc ![W,c,p,q] i) z) Fin.elim0 ↔
        z = if i = p then seqAt W c q else if i = q then seqAt W c p else seqAt W c i := by
    simp only [φ, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq,
      L2Formula.holds_not, holds_seqAtEqFormula_iff hI0, L2Term.eval_var]
    change ((i = p ∧ seqAt W c q = z) ∨
      (i ≠ p ∧ i = q ∧ seqAt W c p = z) ∨
      (i ≠ p ∧ i ≠ q ∧ seqAt W c i = z)) ↔ _
    by_cases hip : i = p
    · subst i
      simp [eq_comm]
    · by_cases hiq : i = q
      · subst i
        simp [hip,eq_comm]
      · simp [hip,hiq,eq_comm]
  have htotal : ∀ i < k, ∃ z < exp2 W,
      φ.Holds (Fin.snoc (Fin.snoc ![W,c,p,q] i) z) Fin.elim0 := by
    intro i _
    refine ⟨if i = p then seqAt W c q else if i = q then seqAt W c p else seqAt W c i, ?_,
      (hev _ _).mpr rfl⟩
    split_ifs <;> exact seqAt_lt hI0 _ _ _
  obtain ⟨d,hd,hvals⟩ := exists_seq_code_of_isigma0 hI0 φ hφ ![W,c,p,q]
    Fin.elim0 (fun j ↦ j.elim0) W k htotal
  exact ⟨d,hd,fun i hi ↦ (hev _ _).mp (hvals i hi)⟩

end BoundedHindman.DTwoBounding
