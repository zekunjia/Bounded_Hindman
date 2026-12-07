import Bounded_Hindman.AffineExtraction
import Bounded_Hindman.StableRamseyDefs

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace StableRamsey

open ExpArith

def colorEqFormula {m : ℕ} (e : Bool) (tx ty : L2Term m) : L2Formula m 2 :=
  if e then mPairMemFormula 1 tx ty else (mPairMemFormula 1 tx ty).not

theorem isSigma0_colorEqFormula {m : ℕ} (e : Bool) (tx ty : L2Term m) :
    (colorEqFormula e tx ty).IsSigma0 := by
  cases e
  · exact (isSigma0_mPairMemFormula _ _ _).not
  · exact isSigma0_mPairMemFormula _ _ _

theorem holds_colorEqFormula_iff (hI0 : ModelsISigma 0 M S)
    (f : M → M → Bool) (G : Set M) {m : ℕ} (e : Bool)
    (tx ty : L2Term m) (v : Fin m → M) :
    (colorEqFormula e tx ty).Holds v ![G,arraySet f] ↔
      f (tx.eval v) (ty.eval v) = e := by
  cases e <;>
    simp only [colorEqFormula, Bool.false_eq_true, ite_false, ite_true,
      L2Formula.holds_not, holds_mPairMemFormula_iff hI0,
      Matrix.cons_val_one, Matrix.cons_val_zero, pair_mem_arraySet_iff hI0]
  exact Bool.eq_false_iff.symm

theorem exists_common_stabilization_bound (hI0 : ModelsISigma 0 M S)
    (hB2 : ModelsBSigma 2 M S) (f : M → M → Bool) (hf : arraySet f ∈ S)
    (G : Set M) (hG : G ∈ S) (e : Bool)
    (hlim : ∀ a ∈ G, ∃ t : M, ∀ s : M, t ≤ s → f a s = e) (x : M) :
    ∃ B : M, ∀ a ≤ x, a ∈ G → ∀ s : M, B ≤ s → f a s = e := by
  let φ : L2Formula 2 2 :=
    (L2Formula.imp (.and (.mem 0 (.var 0)) (.le (.var 1) (.var 2)))
      (colorEqFormula e (.var 0) (.var 2))).all
  have hφ : φ.IsSigma 2 := .of_isPi (.all_isSigma0
    (.imp (.and (.mem _ _) (.le _ _)) (isSigma0_colorEqFormula _ _ _)))
  have hP : ∀ j : Fin 2, (![G,arraySet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hG
    · exact hf
  have hev (a t : M) : φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 a) t) ![G,arraySet f] ↔
      ∀ s : M, a ∈ G ∧ t ≤ s → f a s = e := by
    simp only [φ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_and,
      L2Formula.holds_mem, L2Formula.holds_le, L2Term.eval_var,
      holds_colorEqFormula_iff hI0]
    rfl
  obtain ⟨B,hB⟩ := hB2 φ hφ Fin.elim0 ![G,arraySet f] hP (x+1) (by
    intro a _
    by_cases ha : a ∈ G
    · obtain ⟨t,ht⟩ := hlim a ha
      exact ⟨t,(hev a t).mpr (fun s hs ↦ ht s hs.2)⟩
    · exact ⟨0,(hev a 0).mpr (fun _ hs ↦ False.elim (ha hs.1))⟩)
  refine ⟨B,fun a hax ha s hBs ↦ ?_⟩
  obtain ⟨t,htB,hstab⟩ := hB a (hax.trans_lt (ExpArith.lt_add_one x))
  exact (hev a t).mp hstab s ⟨ha,(le_of_lt htB).trans hBs⟩

def Step (f : M → M → Bool) (G : Set M) (e : Bool) (x y : M) : Prop :=
  x < y ∧ y ∈ G ∧ ∀ a ≤ x, a ∈ G → f a y = e

def stepFormula {m : ℕ} (e : Bool) (tx ty : L2Term m) : L2Formula m 2 :=
  .and (.lt tx ty) (.and (.mem 0 ty)
    (.bdAllLe tx (.imp (.mem 0 (.var (Fin.last m)))
      (colorEqFormula e (.var (Fin.last m)) ty.lift))))

theorem isSigma0_stepFormula {m : ℕ} (e : Bool) (tx ty : L2Term m) :
    (stepFormula e tx ty).IsSigma0 :=
  .and (.lt _ _) (.and (.mem _ _)
    (.bdAllLe _ (.imp (.mem _ _) (isSigma0_colorEqFormula _ _ _))))

theorem holds_stepFormula_iff (hI0 : ModelsISigma 0 M S)
    (f : M → M → Bool) (G : Set M) {m : ℕ} (e : Bool)
    (tx ty : L2Term m) (v : Fin m → M) :
    (stepFormula e tx ty).Holds v ![G,arraySet f] ↔
      Step f G e (tx.eval v) (ty.eval v) := by
  simp only [stepFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_mem, L2Formula.holds_bdAllLe, L2Formula.holds_imp,
    holds_colorEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_lift,
    Matrix.cons_val_zero, Fin.snoc_last, Step]

theorem exists_step (hI0 : ModelsISigma 0 M S) (hB2 : ModelsBSigma 2 M S)
    (f : M → M → Bool) (hf : arraySet f ∈ S) (G : Set M) (hG : G ∈ S)
    (hGu : Unbounded G) (e : Bool)
    (hlim : ∀ a ∈ G, ∃ t : M, ∀ s : M, t ≤ s → f a s = e) (x : M) :
    ∃ y : M, Step f G e x y := by
  obtain ⟨B,hB⟩ := exists_common_stabilization_bound hI0 hB2 f hf G hG e hlim x
  obtain ⟨y,hyG,hxy⟩ := hGu (x+B)
  exact ⟨y,le_self_add.trans_lt hxy,hyG,
    fun a hax ha ↦ hB a hax ha y (le_add_self.trans (le_of_lt hxy))⟩

theorem exists_coded_step (hRCA : ModelsRCA0 M S)
    (f : M → M → Bool) (hf : arraySet f ∈ S) (G : Set M) (hG : G ∈ S)
    (e : Bool) (htotal : ∀ x : M, ∃ y : M, Step f G e x y) :
    ∃ g : M → M, IsCodedFun M S g ∧ ∀ x : M, Step f G e x (g x) := by
  have hP : ∀ j : Fin 2, (![G,arraySet f] : Fin 2 → Set M) j ∈ S := by
    intro j
    fin_cases j
    · exact hG
    · exact hf
  have hleast (x : M) : ∃ y : M, Step f G e x y ∧ ∀ z < y, ¬ Step f G e x z := by
    let φ : L2Formula 2 2 := stepFormula e (.var 0) (.var 1)
    have hev (y : M) : φ.Holds (Fin.snoc ![x] y) ![G,arraySet f] ↔ Step f G e x y :=
      holds_stepFormula_iff hRCA.1.1 f G e _ _ _
    obtain ⟨y,hy⟩ := htotal x
    obtain ⟨z,hz,hmin⟩ := exists_least_sigma0 hRCA.1.1 φ (isSigma0_stepFormula _ _ _)
      ![x] ![G,arraySet f] hP ⟨y,(hev y).mpr hy⟩
    exact ⟨z,(hev z).mp hz,fun w hw hstep ↦ hmin w hw ((hev w).mpr hstep)⟩
  let g : M → M := fun x ↦ Classical.choose (hleast x)
  have hg (x : M) : Step f G e x (g x) ∧ ∀ z < g x, ¬ Step f G e x z :=
    Classical.choose_spec (hleast x)
  let ψ : L2Formula 2 2 := .and (stepFormula e (.var 0) (.var 1))
    (.bdAllLt (.var 1) ((stepFormula e (.var 0) (.var 2)).not))
  have hψ : ψ.IsSigma0 := .and (isSigma0_stepFormula _ _ _)
    (.bdAllLt _ (isSigma0_stepFormula _ _ _).not)
  refine ⟨g,?_,fun x ↦ (hg x).1⟩
  apply hRCA.1.isCodedFun_of_isSigma0 ψ hψ Fin.elim0 ![G,arraySet f] hP g
  intro x y
  simp only [ψ,L2Formula.holds_and,L2Formula.holds_bdAllLt,L2Formula.holds_not,
    holds_stepFormula_iff hRCA.1.1,L2Term.eval_var]
  change (Step f G e x y ∧ ∀ z < y, ¬ Step f G e x z) ↔ g x = y
  constructor
  · rintro ⟨hy,hmin⟩
    apply le_antisymm
    · by_contra h
      exact (hg x).2 y (not_le.mp h) hy
    · by_contra h
      exact hmin (g x) (not_le.mp h) (hg x).1
  · intro h
    simpa only [h] using hg x

theorem homogeneous_set_of_coded_step (hRCA : ModelsRCA0 M S)
    (f : M → M → Bool) (G : Set M) (e : Bool)
    (g : M → M) (hg : IsCodedFun M S g)
    (hstep : ∀ x : M, Step f G e x (g x)) :
    ∃ H ∈ S, Unbounded H ∧ ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = e := by
  let u := Affine.iterate hRCA g hg
  have hgt : ∀ x : M, x < g x := fun x ↦ (hstep x).1
  have hu : IsCodedFun M S u := Affine.isCodedFun_iterate hRCA g hg
  have hge : ∀ i : M, i ≤ u i := Affine.iterate_ge_id hRCA g hg hgt
  have hmono : StrictMono u := Affine.iterate_strictMono hRCA g hg hgt
  have hrec (i : M) : u (i+1) = g (u i) := Affine.iterate_succ hRCA g hg i
  let H := Affine.affineRange u 0
  have hH : H ∈ S := Affine.affineRange_mem hRCA u hu hge 0
  have hHu : Unbounded H := by
    intro b
    refine ⟨u (b+1),?_,(ExpArith.lt_add_one b).trans_le (hge (b+1))⟩
    exact ⟨b,by simp⟩
  refine ⟨H,hH,hHu,?_⟩
  intro x hx y hy hxy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  simp only [zero_add] at hi hj
  subst x
  subst y
  have hij : i < j := by
    by_contra h
    have hji : j+1 ≤ i+1 := add_le_add (not_lt.mp h) le_rfl
    exact (not_lt_of_ge (hmono.monotone hji)) hxy
  have hiG : u (i+1) ∈ G := by rw [hrec]; exact (hstep (u i)).2.1
  rw [hrec j]
  exact (hstep (u j)).2.2 (u (i+1))
    (hmono.monotone (add_one_le_iff.mpr hij)) hiG

end StableRamsey

theorem modelsSRTTwo_of_modelsDTwo_of_modelsBSigmaTwo (hRCA : ModelsRCA0 M S)
    (hD : ModelsDTwo M S) (hB2 : ModelsBSigma 2 M S) : ModelsSRTTwo M S := by
  intro f hf hstable
  obtain ⟨G,hG,hGu,e,hlim⟩ := hD f hf hstable
  obtain ⟨g,hg,hstep⟩ := StableRamsey.exists_coded_step hRCA f hf G hG e
    (StableRamsey.exists_step hRCA.1.1 hB2 f hf G hG hGu e hlim)
  obtain ⟨H,hH,hHu,hhom⟩ :=
    StableRamsey.homogeneous_set_of_coded_step hRCA f G e g hg hstep
  exact ⟨H,hH,hHu,e,hhom⟩

end BoundedHindman
