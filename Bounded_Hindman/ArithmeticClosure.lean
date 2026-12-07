import PaperLib.Logic.ReverseMathematics.WeakArithmeticPrinciples

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def codedGraph (f : M → M) : Set M :=
  {p | ∃ x : M, p = ExpArith.mPair x (f x)}

theorem codedGraph_mem_iff {f : M → M} :
    codedGraph f ∈ S ↔ IsCodedFun M S f := Iff.rfl

theorem pair_mem_codedGraph_iff (hI0 : ModelsISigma 0 M S)
    (f : M → M) (x y : M) :
    ExpArith.mPair x y ∈ codedGraph f ↔ f x = y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hx, hy⟩ := ExpArith.mPair_injective hI0 hz
    subst z
    exact hy.symm
  · intro h
    exact ⟨x, by rw [h]⟩

theorem exists_bounded_witnesses_sigma0
    (hRCA : ModelsRCA0 M S) {m k : ℕ}
    (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (P : Fin k → Set M) (hP : ∀ j, P j ∈ S)
    (a : M) :
    ∃ b : M, ∀ x < a,
      (∃ y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) P) →
      ∃ y < b, φ.Holds (Fin.snoc (Fin.snoc v x) y) P := by
  exact ((modelsISigma_one_iff_modelsSPi_zero hRCA.1.1).mp hRCA.2)
    φ (.of_isSigma0 hφ) v P hP a

theorem exists_bounded_witnesses_of_sigma0_definition
    (hRCA : ModelsRCA0 M S) {m k : ℕ}
    (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (P : Fin k → Set M) (hP : ∀ j, P j ∈ S)
    (R : M → M → Prop)
    (hR : ∀ x y, φ.Holds (Fin.snoc (Fin.snoc v x) y) P ↔ R x y)
    (a : M) :
    ∃ b : M, ∀ x < a, (∃ y, R x y) → ∃ y < b, R x y := by
  obtain ⟨b, hb⟩ := exists_bounded_witnesses_sigma0 hRCA φ hφ v P hP a
  refine ⟨b, fun x hx hex ↦ ?_⟩
  obtain ⟨y, hy⟩ := hex
  obtain ⟨z, hz, hφz⟩ := hb x hx ⟨y, (hR x y).mpr hy⟩
  exact ⟨z, hz, (hR x z).mp hφz⟩

theorem exists_first_occurrence_bound
    (hRCA : ModelsRCA0 M S) (r : M → M) (hr : IsCodedFun M S r)
    (B : M) (hB : ∀ i, r i < B) :
    ∃ t : M, ∀ i : M, ∃ j < t, r j = r i := by
  let φ : L2Formula 2 1 :=
    ExpArith.mPairMemFormula 0 (.var 1) (.var 0)
  have hφ : φ.IsSigma0 := ExpArith.isSigma0_mPairMemFormula _ _ _
  have hgraph : codedGraph r ∈ S := hr
  have hP : ∀ j : Fin 1, (![codedGraph r] : Fin 1 → Set M) j ∈ S := by
    intro j
    fin_cases j
    exact hgraph
  have hφ_eval (a i : M) :
      φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 a) i) ![codedGraph r] ↔ r i = a := by
    rw [ExpArith.holds_mPairMemFormula_iff hRCA.1.1]
    exact pair_mem_codedGraph_iff hRCA.1.1 r i a
  obtain ⟨t, ht⟩ := exists_bounded_witnesses_sigma0
    hRCA φ hφ Fin.elim0 ![codedGraph r] hP B
  refine ⟨t, fun i ↦ ?_⟩
  obtain ⟨j, hj, hφj⟩ := ht (r i) (hB i) ⟨i, (hφ_eval (r i) i).mpr rfl⟩
  exact ⟨j, hj, (hφ_eval (r i) j).mp hφj⟩

theorem exists_eventually_constant_of_monotone_bounded
    (hRCA : ModelsRCA0 M S) (r : M → M) (hr : IsCodedFun M S r)
    (B : M) (hB : ∀ i, r i < B) (hmono : Monotone r) :
    ∃ t : M, ∀ i : M, t ≤ i → r i = r t := by
  obtain ⟨t, ht⟩ := exists_first_occurrence_bound hRCA r hr B hB
  refine ⟨t, fun i hi ↦ ?_⟩
  obtain ⟨j, hj, hji⟩ := ht i
  exact le_antisymm (hji ▸ hmono (le_of_lt hj)) (hmono hi)

theorem bounded_image_value_anchors
    (hRCA : ModelsRCA0 M S) (A : Set M) (hA : A ∈ S)
    (f : M → M) (hf : IsCodedFun M S f) (B : M) :
    ∃ D : M, ∀ a < B,
      (∃ x ∈ A, f x = a) → ∃ x < D, x ∈ A ∧ f x = a := by
  let φ : L2Formula 2 2 :=
    .and (.mem 0 (.var 1)) (ExpArith.mPairMemFormula 1 (.var 1) (.var 0))
  have hφ : φ.IsSigma0 :=
    .and (.mem _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _)
  have hgraph : codedGraph f ∈ S := hf
  have hP : ∀ j : Fin 2, (![A, codedGraph f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hA
    · exact hgraph
  have hφ_eval (a x : M) :
      φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 a) x) ![A, codedGraph f] ↔
      x ∈ A ∧ f x = a := by
    simp only [φ, L2Formula.holds_and, L2Formula.holds_mem,
      ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var]
    exact and_congr_right fun _ ↦ pair_mem_codedGraph_iff hRCA.1.1 f x a
  exact exists_bounded_witnesses_of_sigma0_definition hRCA φ hφ Fin.elim0
    ![A, codedGraph f] hP (fun a x ↦ x ∈ A ∧ f x = a) hφ_eval B

theorem bounded_image_anchors
    (hRCA : ModelsRCA0 M S) (A : Set M) (hA : A ∈ S)
    (f : M → M) (hf : IsCodedFun M S f) (B : M)
    (hbound : ∀ x ∈ A, f x < B) :
    ∃ D : M, ∀ x ∈ A, ∃ y < D, y ∈ A ∧ f y = f x := by
  obtain ⟨D, hD⟩ := bounded_image_value_anchors hRCA A hA f hf B
  exact ⟨D, fun x hx ↦ hD (f x) (hbound x hx) ⟨x, hx, rfl⟩⟩

theorem bounded_image_has_max
    (hRCA : ModelsRCA0 M S) (A : Set M) (hA : A ∈ S) (hne : A.Nonempty)
    (f : M → M) (hf : IsCodedFun M S f) (B : M)
    (hbound : ∀ x ∈ A, f x < B) :
    ∃ x ∈ A, ∀ y ∈ A, f y ≤ f x := by
  obtain ⟨D, hD⟩ := bounded_image_anchors hRCA A hA f hf B hbound
  let ψ : L2Formula 2 2 := .bdExLt (.var 0)
    (.and (.mem 0 (.var 2)) (ExpArith.mPairMemFormula 1 (.var 2) (.var 1)))
  have hψ : ψ.IsSigma0 :=
    .bdExLt _ (.and (.mem _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _))
  have hgraph : codedGraph f ∈ S := hf
  have hP : ∀ j : Fin 2, (![A, codedGraph f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hA
    · exact hgraph
  have hψ_eval (a : M) :
      ψ.Holds (Fin.snoc ![D] a) ![A, codedGraph f] ↔
      ∃ x < D, x ∈ A ∧ f x = a := by
    simp only [ψ, L2Formula.holds_bdExLt, L2Formula.holds_and, L2Formula.holds_mem,
      ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ pair_mem_codedGraph_iff hRCA.1.1 f x a
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨z₀, hz₀D, hz₀A, hfz₀⟩ := hD x₀ hx₀
  obtain ⟨a, haB, hψa, hmax⟩ := exists_greatest_sigma0 hRCA.1.1 ψ hψ ![D]
    ![A, codedGraph f] hP B
    ⟨f x₀, hbound x₀ hx₀, (hψ_eval (f x₀)).mpr ⟨z₀, hz₀D, hz₀A, hfz₀⟩⟩
  obtain ⟨x, hxD, hxA, hfx⟩ := (hψ_eval a).mp hψa
  refine ⟨x, hxA, fun y hy ↦ ?_⟩
  by_contra hgt
  have hlt : a < f y := by simpa only [hfx] using (not_le.mp hgt)
  obtain ⟨z, hzD, hzA, hfz⟩ := hD y hy
  exact hmax (f y) (hbound y hy) hlt ((hψ_eval (f y)).mpr ⟨z, hzD, hzA, hfz⟩)

set_option maxHeartbeats 1000000 in

theorem exists_unbounded_coded_subset_of_image
    (hRCA : ModelsRCA0 M S) (A : Set M) (hA : A ∈ S)
    (f : M → M) (hf : IsCodedFun M S f) (hle : ∀ x, f x ≤ x)
    (hunb : ∀ b : M, ∃ x ∈ A, b < f x) :
    ∃ G : Set M, G ∈ S ∧
      (∀ b : M, ∃ a ∈ G, b < a) ∧
      ∀ a ∈ G, ∃ x ∈ A, f x = a := by
  classical
  let P : Fin 2 → Set M := ![A, codedGraph f]
  have hP : ∀ j, P j ∈ S := by
    intro j
    fin_cases j
    · exact hA
    · exact hf
  let E : Set M := {x | x ∈ A ∧ ∀ y < x, y ∈ A → f y < f x}
  let recordFormula : L2Formula 1 2 := .bdExLe (.var 0)
    (.and (ExpArith.mPairMemFormula 1 (.var 0) (.var 1))
      (.and (.mem 0 (.var 0))
        (.bdAllLt (.var 0) (.imp (.mem 0 (.var 2))
          (.bdExLt (.var 1) (ExpArith.mPairMemFormula 1 (.var 2) (.var 3)))))))
  have hrecord : recordFormula.IsSigma0 :=
    .bdExLe _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
      (.and (.mem _ _) (.bdAllLt _ (.imp (.mem _ _)
        (.bdExLt _ (ExpArith.isSigma0_mPairMemFormula _ _ _))))))
  have record_eval (x : M) : recordFormula.Holds ![x] P ↔ x ∈ E := by
    have hraw : recordFormula.Holds ![x] P ↔
        ∃ a ≤ x, f x = a ∧ x ∈ A ∧ ∀ y < x, y ∈ A → ∃ z < a, f y = z := by
      simp only [recordFormula, L2Formula.holds_bdExLe, L2Formula.holds_bdAllLt,
        L2Formula.holds_and, L2Formula.holds_imp, L2Formula.holds_bdExLt,
        L2Formula.holds_mem, ExpArith.holds_mPairMemFormula_iff hRCA.1.1,
        L2Term.eval_var, P]
      change (∃ a ≤ x, ExpArith.mPair x a ∈ codedGraph f ∧ x ∈ A ∧
        ∀ y < x, y ∈ A → ∃ z < a, ExpArith.mPair y z ∈ codedGraph f) ↔ _
      simp only [pair_mem_codedGraph_iff hRCA.1.1]
    rw [hraw]
    constructor
    · rintro ⟨a, _, hfa, hx, hall⟩
      refine ⟨hx, fun y hy hyA ↦ ?_⟩
      obtain ⟨z, hza, hfz⟩ := hall y hy hyA
      simpa only [← hfa, ← hfz] using hza
    · rintro ⟨hx, hall⟩
      exact ⟨f x, hle x, rfl, hx, fun y hy hyA ↦ ⟨f y, hall y hy hyA, rfl⟩⟩
  have record_eval_any (w : Fin 1 → M) :
      recordFormula.Holds w P ↔ w 0 ∈ E := by
    have hw : w = ![w 0] := by ext j; fin_cases j; rfl
    rw [hw]
    exact record_eval (w 0)
  let good : L2Formula 2 2 := .and (.mem 0 (.var 1))
    (.bdExLe (.var 1) (.and (ExpArith.mPairMemFormula 1 (.var 1) (.var 2))
      (.lt (.var 0) (.var 2))))
  have hgood : good.IsSigma0 :=
    .and (.mem _ _) (.bdExLe _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _) (.lt _ _)))
  have good_eval (b x : M) : good.Holds (Fin.snoc ![b] x) P ↔ x ∈ A ∧ b < f x := by
    have hraw : good.Holds (Fin.snoc ![b] x) P ↔
        x ∈ A ∧ ∃ a ≤ x, f x = a ∧ b < a := by
      simp only [good, L2Formula.holds_and, L2Formula.holds_bdExLe,
        L2Formula.holds_mem, L2Formula.holds_lt,
        ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var, P]
      change (x ∈ A ∧ ∃ a ≤ x, ExpArith.mPair x a ∈ codedGraph f ∧ b < a) ↔ _
      simp only [pair_mem_codedGraph_iff hRCA.1.1]
    rw [hraw]
    constructor
    · rintro ⟨hx, a, _, hfa, hba⟩
      exact ⟨hx, hfa ▸ hba⟩
    · rintro ⟨hx, hbf⟩
      exact ⟨hx, f x, hle x, rfl, hbf⟩
  have record_unbounded (b : M) : ∃ x ∈ E, b < f x := by
    obtain ⟨x₀, hx₀, hb₀⟩ := hunb b
    obtain ⟨x, hxgood, hmin⟩ := exists_least_sigma0 hRCA.1.1 good hgood ![b] P hP
      ⟨x₀, (good_eval b x₀).mpr ⟨hx₀, hb₀⟩⟩
    obtain ⟨hxA, hbfx⟩ := (good_eval b x).mp hxgood
    refine ⟨x, ⟨hxA, fun y hy hyA ↦ ?_⟩, hbfx⟩
    have hyb : f y ≤ b := by
      by_contra h
      exact hmin y hy ((good_eval b y).mpr ⟨hyA, not_le.mp h⟩)
    exact lt_of_le_of_lt hyb hbfx
  let ρ₂ : Fin 1 → Fin 2 := fun _ ↦ 1
  let ρ₄ : Fin 1 → Fin 4 := fun _ ↦ 3
  let imageFormula : L2Formula 1 2 :=
    ((recordFormula.renameVars ρ₂).and
      (ExpArith.mPairMemFormula 1 (.var 1) (.var 0))).ex
  have himage : imageFormula.IsSigma 1 :=
    .ex_isSigma0 (.and (hrecord.renameVars ρ₂) (ExpArith.isSigma0_mPairMemFormula _ _ _))
  have image_eval (a : M) : imageFormula.Holds ![a] P ↔ ∃ x ∈ E, f x = a := by
    simp only [imageFormula, L2Formula.holds_ex, L2Formula.holds_and,
      L2Formula.holds_renameVars, record_eval_any,
      ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var, P,
      Function.comp_apply, ρ₂]
    change (∃ x ∈ E, ExpArith.mPair x a ∈ codedGraph f) ↔ _
    simp only [pair_mem_codedGraph_iff hRCA.1.1]
  let complementFormula : L2Formula 1 2 :=
    ((recordFormula.renameVars ρ₂).and
      (.bdExLe (.var 1)
        (.and (ExpArith.mPairMemFormula 1 (.var 1) (.var 2))
          (.and (.lt (.var 0) (.var 2))
            (.bdAllLe (.var 1)
              (((recordFormula.renameVars ρ₄).and
                (ExpArith.mPairMemFormula 1 (.var 3) (.var 0))).not)))))).ex
  have hcomplement : complementFormula.IsSigma 1 :=
    .ex_isSigma0 (.and (hrecord.renameVars ρ₂)
      (.bdExLe _ (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
        (.and (.lt _ _) (.bdAllLe _
          (.not (.and (hrecord.renameVars ρ₄) (ExpArith.isSigma0_mPairMemFormula _ _ _))))))))
  have complement_eval (a : M) : complementFormula.Holds ![a] P ↔
      ∃ y ∈ E, a < f y ∧ ∀ x ≤ y, ¬ (x ∈ E ∧ f x = a) := by
    have hraw : complementFormula.Holds ![a] P ↔
        ∃ y ∈ E, ∃ z ≤ y, f y = z ∧ a < z ∧
          ∀ x ≤ y, ¬ (x ∈ E ∧ f x = a) := by
      simp only [complementFormula, L2Formula.holds_ex, L2Formula.holds_and,
        L2Formula.holds_renameVars, record_eval_any, L2Formula.holds_bdExLe,
        L2Formula.holds_lt, L2Formula.holds_bdAllLe, L2Formula.holds_not,
        ExpArith.holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var, P,
        Function.comp_apply, ρ₂, ρ₄]
      change (∃ y ∈ E, ∃ z ≤ y, ExpArith.mPair y z ∈ codedGraph f ∧ a < z ∧
        ∀ x ≤ y, ¬ (x ∈ E ∧ ExpArith.mPair x a ∈ codedGraph f)) ↔ _
      simp only [pair_mem_codedGraph_iff hRCA.1.1]
    rw [hraw]
    constructor
    · rintro ⟨y, hy, z, _, hfz, haz, hnone⟩
      exact ⟨y, hy, hfz ▸ haz, hnone⟩
    · rintro ⟨y, hy, haf, hnone⟩
      exact ⟨y, hy, f y, hle y, rfl, haf, hnone⟩
  have complement_iff (a : M) :
      complementFormula.Holds ![a] P ↔ ¬ imageFormula.Holds ![a] P := by
    rw [complement_eval, image_eval]
    constructor
    · rintro ⟨y, hy, hay, hnone⟩ ⟨x, hx, hfx⟩
      rcases le_or_gt x y with hxy | hyx
      · exact hnone x hxy ⟨hx, hfx⟩
      · have hyf : f y < f x := hx.2 y hyx hy.1
        exact (not_lt_of_ge (le_of_lt hay)) (hfx ▸ hyf)
    · intro hnone
      obtain ⟨y, hy, hay⟩ := record_unbounded a
      exact ⟨y, hy, hay, fun x _ hx ↦ hnone ⟨x, hx.1, hx.2⟩⟩
  obtain ⟨ψ, hψ, hψ_eval⟩ := L2Formula.exists_isPi_iff_not_of_isSigma hcomplement
  have snoc_empty (a : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    ext j
    fin_cases j
    rfl
  have hsame (a : M) : imageFormula.Holds (Fin.snoc Fin.elim0 a) P ↔
      ψ.Holds (Fin.snoc Fin.elim0 a) P := by
    rw [snoc_empty]
    rw [hψ_eval M]
    rw [complement_iff, not_not]
  let G : Set M := {a | imageFormula.Holds (Fin.snoc Fin.elim0 a) P}
  have hG : G ∈ S := hRCA.1.2 imageFormula ψ himage hψ Fin.elim0 P hP hsame
  have mem_G (a : M) : a ∈ G ↔ ∃ x ∈ E, f x = a := by
    change imageFormula.Holds (Fin.snoc Fin.elim0 a) P ↔ _
    rw [snoc_empty, image_eval]
  refine ⟨G, hG, fun b ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨x, hx, hb⟩ := record_unbounded b
    exact ⟨f x, (mem_G (f x)).mpr ⟨x, hx, rfl⟩, hb⟩
  · obtain ⟨x, hx, hfx⟩ := (mem_G a).mp ha
    exact ⟨x, hx.1, hfx⟩

end BoundedHindman
