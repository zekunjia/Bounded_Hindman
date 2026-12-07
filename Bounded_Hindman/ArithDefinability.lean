import Bounded_Hindman.ArithmeticClosure
import PaperLib.Logic.ReverseMathematics.WeakSubsystemEquiv

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def ArithDefinable {n : ℕ} (S : Set (Set M)) (P : (Fin n → M) → Prop) : Prop :=
  ∃ m k : ℕ, ∃ params : Fin m → M, ∃ sets : Fin k → Set M,
    ∃ φ : L2Formula (m + n) k,
      (∀ j, sets j ∈ S) ∧
        ∀ v : Fin n → M, φ.Holds (Fin.append params v) sets ↔ P v

def ArithFunction {n : ℕ} (S : Set (Set M)) (f : (Fin n → M) → M) : Prop :=
  ArithDefinable S (fun v : Fin (n + 1) → M ↦
    f (fun i ↦ v i.castSucc) = v (Fin.last n))

namespace ArithDefinable

variable {n p : ℕ} {P Q : (Fin n → M) → Prop}

theorem of_formula_params {m k : ℕ} (φ : L2Formula (m + n) k)
    (params : Fin m → M) (sets : Fin k → Set M) (hsets : ∀ j, sets j ∈ S) :
    ArithDefinable S (fun v ↦ φ.Holds (Fin.append params v) sets) :=
  ⟨m, k, params, sets, φ, hsets, fun _ ↦ Iff.rfl⟩

theorem of_formula {k : ℕ} (φ : L2Formula n k)
    (sets : Fin k → Set M) (hsets : ∀ j, sets j ∈ S) :
    ArithDefinable S (fun v ↦ φ.Holds v sets) := by
  refine ⟨0, k, Fin.elim0, sets, φ.renameVars (Fin.natAdd 0), hsets, fun v ↦ ?_⟩
  rw [L2Formula.holds_renameVars]
  exact φ.holds_congr (fun i ↦ Fin.append_right _ _ i) (fun _ ↦ rfl)

theorem congr (hP : ArithDefinable S P) (h : ∀ v, P v ↔ Q v) :
    ArithDefinable S Q := by
  obtain ⟨m, k, params, sets, φ, hsets, hφ⟩ := hP
  exact ⟨m, k, params, sets, φ, hsets, fun v ↦ (hφ v).trans (h v)⟩

theorem not (hP : ArithDefinable S P) : ArithDefinable S (fun v ↦ ¬ P v) := by
  obtain ⟨m, k, params, sets, φ, hsets, hφ⟩ := hP
  exact ⟨m, k, params, sets, φ.not, hsets, fun v ↦
    (L2Formula.holds_not φ (Fin.append params v) sets).trans (not_congr (hφ v))⟩

theorem and (hP : ArithDefinable S P) (hQ : ArithDefinable S Q) :
    ArithDefinable S (fun v ↦ P v ∧ Q v) := by
  obtain ⟨m₁, k₁, a₁, A₁, φ₁, hA₁, hφ₁⟩ := hP
  obtain ⟨m₂, k₂, a₂, A₂, φ₂, hA₂, hφ₂⟩ := hQ
  let ρ₁ : Fin (m₁ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  let ψ₁ := (φ₁.renameVars ρ₁).mapParams (Fin.castAdd k₂)
  let ψ₂ := (φ₂.renameVars ρ₂).mapParams (Fin.natAdd k₁)
  refine ⟨m₁ + m₂, k₁ + k₂, Fin.append a₁ a₂, Fin.append A₁ A₂,
    ψ₁.and ψ₂, ?_, fun v ↦ ?_⟩
  · exact Fin.addCases (fun i ↦ by simpa using hA₁ i) (fun i ↦ by simpa using hA₂ i)
  · have hv₁ : (Fin.append (Fin.append a₁ a₂) v) ∘ ρ₁ = Fin.append a₁ v := by
      funext i
      exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
    have hv₂ : (Fin.append (Fin.append a₁ a₂) v) ∘ ρ₂ = Fin.append a₂ v := by
      funext i
      exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
    have hS₁ : (Fin.append A₁ A₂) ∘ Fin.castAdd k₂ = A₁ := by funext i; simp
    have hS₂ : (Fin.append A₁ A₂) ∘ Fin.natAdd k₁ = A₂ := by funext i; simp
    simp only [ψ₁, ψ₂, L2Formula.holds_and, L2Formula.holds_mapParams,
      L2Formula.holds_renameVars, hv₁, hv₂, hS₁, hS₂, hφ₁, hφ₂]

theorem or (hP : ArithDefinable S P) (hQ : ArithDefinable S Q) :
    ArithDefinable S (fun v ↦ P v ∨ Q v) :=
  (hP.not.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem imp (hP : ArithDefinable S P) (hQ : ArithDefinable S Q) :
    ArithDefinable S (fun v ↦ P v → Q v) :=
  (hP.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem iff (hP : ArithDefinable S P) (hQ : ArithDefinable S Q) :
    ArithDefinable S (fun v ↦ P v ↔ Q v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr (fun _ ↦ by tauto)

theorem reindex (hP : ArithDefinable S P) (ρ : Fin n → Fin p) :
    ArithDefinable S (fun v ↦ P (v ∘ ρ)) := by
  obtain ⟨m, k, a, A, φ, hA, hφ⟩ := hP
  let ρ' : Fin (m + n) → Fin (m + p) :=
    Fin.addCases (Fin.castAdd p) (fun i ↦ Fin.natAdd m (ρ i))
  refine ⟨m, k, a, A, φ.renameVars ρ', hA, fun v ↦ ?_⟩
  rw [L2Formula.holds_renameVars]
  have hv : Fin.append a v ∘ ρ' = Fin.append a (v ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hv, hφ]

theorem ex {P : (Fin (n + 1) → M) → Prop} (hP : ArithDefinable S P) :
    ArithDefinable S (fun v ↦ ∃ x : M, P (Fin.snoc v x)) := by
  obtain ⟨m, k, a, A, φ, hA, hφ⟩ := hP
  refine ⟨m, k, a, A, φ.ex, hA, fun v ↦ ?_⟩
  rw [L2Formula.holds_ex]
  exact exists_congr fun x ↦ by simpa only [Fin.append_snoc] using hφ (Fin.snoc v x)

theorem all {P : (Fin (n + 1) → M) → Prop} (hP : ArithDefinable S P) :
    ArithDefinable S (fun v ↦ ∀ x : M, P (Fin.snoc v x)) := by
  obtain ⟨m, k, a, A, φ, hA, hφ⟩ := hP
  refine ⟨m, k, a, A, φ.all, hA, fun v ↦ ?_⟩
  rw [L2Formula.holds_all]
  exact forall_congr' fun x ↦ by simpa only [Fin.append_snoc] using hφ (Fin.snoc v x)

theorem mem {A : Set M} (hA : A ∈ S) (i : Fin n) :
    ArithDefinable S (fun v ↦ v i ∈ A) := by
  exact (of_formula (L2Formula.mem (0 : Fin 1) (.var i)) (fun _ ↦ A) (fun _ ↦ hA)).congr
    (fun _ ↦ Iff.rfl)

theorem truth : ArithDefinable S (fun _ : Fin n → M ↦ True) :=
  (of_formula (L2Formula.top : L2Formula n 0) Fin.elim0 (fun j ↦ j.elim0)).congr
    (fun _ ↦ L2Formula.holds_top _ _)

theorem falsity : ArithDefinable S (fun _ : Fin n → M ↦ False) :=
  (of_formula (L2Formula.falsum : L2Formula n 0) Fin.elim0 (fun j ↦ j.elim0)).congr
    (fun _ ↦ Iff.rfl)

theorem fin_all {q : ℕ} {P : Fin q → (Fin n → M) → Prop}
    (hP : ∀ i, ArithDefinable S (P i)) :
    ArithDefinable S (fun v ↦ ∀ i, P i v) := by
  induction q with
  | zero => exact truth.congr (fun _ ↦ by simp)
  | succ q ih =>
    exact ((hP 0).and (ih (fun i ↦ hP i.succ))).congr
      (fun _ ↦ ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i,
        fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩)

theorem exs {q : ℕ} {P : (Fin (n + q) → M) → Prop} (hP : ArithDefinable S P) :
    ArithDefinable S (fun v : Fin n → M ↦ ∃ w : Fin q → M, P (Fin.append v w)) := by
  induction q with
  | zero =>
    exact hP.congr (fun v ↦ by
      constructor
      · intro hv; exact ⟨Fin.elim0, by simpa using hv⟩
      · rintro ⟨w, hw⟩
        have hw0 : w = Fin.elim0 := funext (fun i ↦ i.elim0)
        simpa [hw0] using hw)
  | succ q ih =>
    exact (ih hP.ex).congr (fun v ↦ by
      constructor
      · rintro ⟨w, x, hx⟩
        exact ⟨Fin.snoc w x, by simpa only [Fin.append_snoc] using hx⟩
      · rintro ⟨w, hw⟩
        refine ⟨Fin.init w, w (Fin.last q), ?_⟩
        simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hw)

theorem comp (hP : ArithDefinable S P)
    (f : Fin n → (Fin p → M) → M) (hf : ∀ i, ArithFunction S (f i)) :
    ArithDefinable S (fun v ↦ P (fun i ↦ f i v)) := by
  have hgraphs (i : Fin n) : ArithDefinable S (fun v : Fin (p + n) → M ↦
      f i (fun j ↦ v (Fin.castAdd n j)) = v (Fin.natAdd p i)) := by
    exact ((hf i).reindex
      (Fin.snoc (fun j : Fin p ↦ Fin.castAdd n j) (Fin.natAdd p i))).congr (fun v ↦ by
        simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last])
  have h := ((hP.reindex (Fin.natAdd p)).and (fin_all hgraphs)).exs
  exact h.congr (fun v ↦ by
    simp only [Fin.append_left, Fin.append_right]
    constructor
    · rintro ⟨w, hw, heq⟩
      have heq' : (fun i ↦ f i v) = w := funext heq
      have henv : Fin.append v w ∘ Fin.natAdd p = w := by funext i; simp
      simpa only [henv, heq'] using hw
    · intro hv
      refine ⟨fun i ↦ f i v, ?_, fun _ ↦ rfl⟩
      have henv : (Fin.append v (fun i ↦ f i v)) ∘ Fin.natAdd p = (fun i ↦ f i v) :=
        by funext i; simp
      simpa only [henv] using hv)

theorem term_eq (t u : L2Term n) :
    ArithDefinable S (fun v ↦ t.eval v = u.eval v) :=
  (of_formula (L2Formula.eq t u : L2Formula n 0) Fin.elim0 (fun j ↦ j.elim0)).congr
    (fun _ ↦ Iff.rfl)

theorem term_le (t u : L2Term n) :
    ArithDefinable S (fun v ↦ t.eval v ≤ u.eval v) :=
  (of_formula (L2Formula.le t u : L2Formula n 0) Fin.elim0 (fun j ↦ j.elim0)).congr
    (fun _ ↦ Iff.rfl)

theorem term_lt (t u : L2Term n) :
    ArithDefinable S (fun v ↦ t.eval v < u.eval v) :=
  (term_le u t).not.congr (fun _ ↦ not_le)

theorem comprehension {P : (Fin 1 → M) → Prop} (hP : ArithDefinable S P)
    (hACA : ModelsACA0 M S) : {x : M | P ![x]} ∈ S := by
  obtain ⟨m, k, a, A, φ, hA, hφ⟩ := hP
  have heq : {x : M | φ.Holds (Fin.snoc a x) A} = {x : M | P ![x]} := by
    ext x
    simpa only [Set.mem_ofPred_eq, Fin.append_right_eq_snoc, Matrix.cons_val_zero] using hφ ![x]
  exact heq ▸ hACA.2 φ a A hA

theorem induction {P : (Fin 1 → M) → Prop} (hP : ArithDefinable S P)
    (hACA : ModelsACA0 M S) (h0 : P ![0])
    (hstep : ∀ x : M, P ![x] → P ![x + 1]) : ∀ x : M, P ![x] := by
  let A : Set M := {x | P ![x]}
  have hA : A ∈ S := hP.comprehension hACA
  let φ : L2Formula 1 1 := .mem 0 (.var (Fin.last 0))
  have hv (x : M) : φ.Holds (Fin.snoc Fin.elim0 x) (fun _ ↦ A) ↔ P ![x] := by
    simp only [φ, L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, A, Set.mem_ofPred_eq]
  exact fun x ↦ (hv x).mp (hACA.1.1.1 φ (.mem _ _) Fin.elim0
    (fun _ ↦ A) (fun _ ↦ hA) ((hv 0).mpr h0)
    (fun y hy ↦ (hv (y + 1)).mpr (hstep y ((hv y).mp hy))) x)

end ArithDefinable

namespace ArithFunction

variable {n p : ℕ} {f g : (Fin n → M) → M}

theorem congr (hf : ArithFunction S f) (h : ∀ v, f v = g v) : ArithFunction S g :=
  ArithDefinable.congr hf (fun v ↦ by rw [h])

theorem term (t : L2Term n) : ArithFunction S (fun v ↦ t.eval v) := by
  exact (ArithDefinable.term_eq t.lift (.var (Fin.last n))).congr
    (fun v ↦ by
      simp only [L2Term.lift_def, L2Term.eval_rename, L2Term.eval_var]
      rfl)

theorem var (i : Fin n) : ArithFunction S (fun v ↦ v i) := term (.var i)

theorem const (a : M) : ArithFunction S (fun _ : Fin n → M ↦ a) := by
  let φ : L2Formula (1 + (n + 1)) 0 :=
    .eq (.var (Fin.castAdd (n + 1) (0 : Fin 1))) (.var (Fin.natAdd 1 (Fin.last n)))
  exact (ArithDefinable.of_formula_params φ (fun _ ↦ a) Fin.elim0
    (fun j ↦ j.elim0)).congr (fun v ↦ by
      simp only [φ, L2Formula.holds_eq, L2Term.eval_var, Fin.append_left, Fin.append_right])

theorem reindex (hf : ArithFunction S f) (ρ : Fin n → Fin p) :
    ArithFunction S (fun v ↦ f (v ∘ ρ)) := by
  exact (ArithDefinable.reindex hf
    (Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last p))).congr (fun v ↦ by
      simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
      rfl)

theorem comp (hf : ArithFunction S f) (g : Fin n → (Fin p → M) → M)
    (hg : ∀ i, ArithFunction S (g i)) :
    ArithFunction S (fun v ↦ f (fun i ↦ g i v)) := by
  let gs : Fin (n + 1) → (Fin (p + 1) → M) → M :=
    Fin.snoc (fun i v ↦ g i (fun j ↦ v j.castSucc)) (fun v ↦ v (Fin.last p))
  have hgs : ∀ i, ArithFunction S (gs i) := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [gs, Fin.snoc_last]
      exact var (Fin.last p)
    | cast i =>
      simp only [gs, Fin.snoc_castSucc]
      exact (hg i).reindex Fin.castSucc
  exact (ArithDefinable.comp hf gs hgs).congr (fun v ↦ by
    simp only [gs, Fin.snoc_castSucc, Fin.snoc_last])

theorem add (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithFunction S (fun v ↦ f v + g v) := by
  have h : ArithFunction S (fun v : Fin 2 → M ↦ v 0 + v 1) :=
    term (.add (.var 0) (.var 1))
  exact (h.comp ![f, g] (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

theorem mul (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithFunction S (fun v ↦ f v * g v) := by
  have h : ArithFunction S (fun v : Fin 2 → M ↦ v 0 * v 1) :=
    term (.mul (.var 0) (.var 1))
  exact (h.comp ![f, g] (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

theorem exp2 (hf : ArithFunction S f) : ArithFunction S (fun v ↦ ExpArith.exp2 (f v)) := by
  have h : ArithFunction S (fun v : Fin 1 → M ↦ ExpArith.exp2 (v 0)) := term (.exp2 (.var 0))
  exact (h.comp (fun _ ↦ f) (fun _ ↦ hf)).congr (fun _ ↦ rfl)

theorem mPair_primitive (hI0 : ModelsISigma 0 M S) :
    ArithFunction S (fun v : Fin 2 → M ↦ ExpArith.mPair (v 0) (v 1)) := by
  exact (ArithDefinable.of_formula
    (ExpArith.mPairEqFormula (.var 0) (.var 1) (.var (Fin.last 2)) : L2Formula 3 0)
      Fin.elim0 (fun j ↦ j.elim0)).congr (fun v ↦
        ExpArith.holds_mPairEqFormula_iff hI0 _ _ _ _ _)

theorem mPair (hI0 : ModelsISigma 0 M S)
    (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithFunction S (fun v ↦ ExpArith.mPair (f v) (g v)) := by
  exact ((mPair_primitive hI0).comp ![f, g]
    (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

theorem seqAt_primitive (hI0 : ModelsISigma 0 M S) :
    ArithFunction S (fun v : Fin 3 → M ↦ ExpArith.seqAt (v 0) (v 1) (v 2)) := by
  exact (ArithDefinable.of_formula
    (ExpArith.seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var (Fin.last 3)) : L2Formula 4 0)
      Fin.elim0 (fun j ↦ j.elim0)).congr (fun v ↦
        ExpArith.holds_seqAtEqFormula_iff hI0 _ _ _ _ _ _)

theorem seqAt (hI0 : ModelsISigma 0 M S)
    {a b c : (Fin n → M) → M} (ha : ArithFunction S a)
    (hb : ArithFunction S b) (hc : ArithFunction S c) :
    ArithFunction S (fun v ↦ ExpArith.seqAt (a v) (b v) (c v)) := by
  exact ((seqAt_primitive hI0).comp ![a, b, c]
    (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

theorem eq (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithDefinable S (fun v ↦ f v = g v) := by
  exact ((ArithDefinable.term_eq (.var (0 : Fin 2)) (.var 1)).comp ![f, g]
    (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ Iff.rfl)

theorem le (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithDefinable S (fun v ↦ f v ≤ g v) := by
  exact ((ArithDefinable.term_le (.var (0 : Fin 2)) (.var 1)).comp ![f, g]
    (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ Iff.rfl)

theorem lt (hf : ArithFunction S f) (hg : ArithFunction S g) :
    ArithDefinable S (fun v ↦ f v < g v) := by
  exact ((ArithDefinable.term_lt (.var (0 : Fin 2)) (.var 1)).comp ![f, g]
    (fun i ↦ by fin_cases i <;> assumption)).congr (fun _ ↦ Iff.rfl)

theorem mem (hf : ArithFunction S f) {A : Set M} (hA : A ∈ S) :
    ArithDefinable S (fun v ↦ f v ∈ A) := by
  exact ((ArithDefinable.mem hA (0 : Fin 1)).comp (fun _ ↦ f) (fun _ ↦ hf)).congr
    (fun _ ↦ Iff.rfl)

theorem mUnpair1_primitive (hI0 : ModelsISigma 0 M S) :
    ArithFunction S (fun v : Fin 1 → M ↦ ExpArith.mUnpair1 (v 0)) := by
  have h : ArithDefinable S (fun v : Fin 3 → M ↦ ExpArith.mPair (v 1) (v 2) = v 0) :=
    (mPair hI0 (var 1) (var 2)).eq (var 0)
  exact h.ex.congr (fun v ↦ by
    simp [Fin.snoc]
    constructor
    · rintro ⟨z, hz⟩
      have hx := congrArg ExpArith.mUnpair1 hz
      simpa only [ExpArith.mUnpair1_mPair hI0] using hx.symm
    · intro hx
      refine ⟨ExpArith.mUnpair2 (v 0), ?_⟩
      simpa only [← hx] using ExpArith.mPair_mUnpair hI0 (v 0))

theorem mUnpair2_primitive (hI0 : ModelsISigma 0 M S) :
    ArithFunction S (fun v : Fin 1 → M ↦ ExpArith.mUnpair2 (v 0)) := by
  have h : ArithDefinable S (fun v : Fin 3 → M ↦ ExpArith.mPair (v 2) (v 1) = v 0) :=
    (mPair hI0 (var 2) (var 1)).eq (var 0)
  exact h.ex.congr (fun v ↦ by
    simp [Fin.snoc]
    constructor
    · rintro ⟨z, hz⟩
      have hx := congrArg ExpArith.mUnpair2 hz
      simpa only [ExpArith.mUnpair2_mPair hI0] using hx.symm
    · intro hx
      refine ⟨ExpArith.mUnpair1 (v 0), ?_⟩
      simpa only [← hx] using ExpArith.mPair_mUnpair hI0 (v 0))

theorem mUnpair1 (hI0 : ModelsISigma 0 M S) (hf : ArithFunction S f) :
    ArithFunction S (fun v ↦ ExpArith.mUnpair1 (f v)) :=
  ((mUnpair1_primitive hI0).comp (fun _ ↦ f) (fun _ ↦ hf)).congr (fun _ ↦ rfl)

theorem mUnpair2 (hI0 : ModelsISigma 0 M S) (hf : ArithFunction S f) :
    ArithFunction S (fun v ↦ ExpArith.mUnpair2 (f v)) :=
  ((mUnpair2_primitive hI0).comp (fun _ ↦ f) (fun _ ↦ hf)).congr (fun _ ↦ rfl)

theorem of_isCodedFun (hI0 : ModelsISigma 0 M S) {f : M → M}
    (hf : IsCodedFun M S f) : ArithFunction S (fun v : Fin 1 → M ↦ f (v 0)) := by
  have h := ((mPair hI0 (var (0 : Fin 2)) (var 1)).mem hf)
  exact h.congr (fun v ↦ pair_mem_codedGraph_iff hI0 f (v 0) (v 1))

theorem isCodedFun {f : (Fin 1 → M) → M} (hf : ArithFunction S f)
    (hACA : ModelsACA0 M S) : IsCodedFun M S (fun x ↦ f ![x]) := by
  have hpair : ArithDefinable S (fun v : Fin 3 → M ↦ ExpArith.mPair (v 1) (v 2) = v 0) :=
    (mPair hACA.1.1.1 (var 1) (var 2)).eq (var 0)
  have hgraph : ArithDefinable S (fun v : Fin 3 → M ↦ f ![v 1] = v 2) := by
    exact (ArithDefinable.reindex hf ![1, 2]).congr (fun v ↦ by
      have hv : (fun i : Fin 1 ↦ (v ∘ ![1, 2]) i.castSucc) = ![v 1] := by
        funext i; fin_cases i; rfl
      simp only [hv]
      rfl)
  have h := ((hpair.and hgraph).ex.ex).comprehension hACA
  have heq : {p : M | ∃ x : M, p = ExpArith.mPair x (f ![x])} =
      {p : M | ∃ x y : M, ExpArith.mPair x y = p ∧ f ![x] = y} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, f ![x], rfl, rfl⟩
    · rintro ⟨x, y, hp, hfxy⟩; exact ⟨x, by rw [hfxy]; exact hp.symm⟩
  rw [isCodedFun_iff, heq]
  simpa [Fin.snoc] using h

theorem isCodedFun₂ {f : (Fin 2 → M) → M} (hf : ArithFunction S f)
    (hACA : ModelsACA0 M S) :
    IsCodedFun M S (fun p ↦ f ![ExpArith.mUnpair1 p, ExpArith.mUnpair2 p]) := by
  have hc := hf.comp
    ![(fun v : Fin 1 → M ↦ ExpArith.mUnpair1 (v 0)),
      (fun v : Fin 1 → M ↦ ExpArith.mUnpair2 (v 0))]
    (fun i ↦ by fin_cases i; exact mUnpair1_primitive hACA.1.1.1
                exact mUnpair2_primitive hACA.1.1.1)
  have hc' : ArithFunction S (fun v : Fin 1 → M ↦
      f ![ExpArith.mUnpair1 (v 0), ExpArith.mUnpair2 (v 0)]) := hc.congr (fun v ↦ by
    congr 1
    funext i
    fin_cases i <;> rfl)
  exact hc'.isCodedFun hACA

theorem ite {P : (Fin n → M) → Prop} (hP : ArithDefinable S P)
    (hf : ArithFunction S f) (hg : ArithFunction S g) [DecidablePred P] :
    ArithFunction S (fun v ↦ if P v then f v else g v) := by
  have hP' := hP.reindex (Fin.castSucc : Fin n → Fin (n + 1))
  exact ((hP'.and hf).or (hP'.not.and hg)).congr (fun v ↦ by
    change ((P (fun i ↦ v i.castSucc) ∧ f (fun i ↦ v i.castSucc) = v (Fin.last n)) ∨
      (¬ P (fun i ↦ v i.castSucc) ∧ g (fun i ↦ v i.castSucc) = v (Fin.last n))) ↔ _
    by_cases h : P (fun i ↦ v i.castSucc) <;> simp [h])

end ArithFunction

namespace ArithDefinable

variable {n p : ℕ}

theorem specialize {P : (Fin (n + p) → M) → Prop} (hP : ArithDefinable S P)
    (a : Fin n → M) : ArithDefinable S (fun v : Fin p → M ↦ P (Fin.append a v)) := by
  let fs : Fin (n + p) → (Fin p → M) → M :=
    Fin.append (fun i _ ↦ a i) (fun i v ↦ v i)
  have hfs : ∀ i, ArithFunction S (fs i) := Fin.addCases
    (fun i ↦ by simpa only [fs, Fin.append_left] using (ArithFunction.const (S := S) (n := p) (a i)))
    (fun i ↦ by simpa only [fs, Fin.append_right] using (ArithFunction.var (S := S) i))
  exact (hP.comp fs hfs).congr (fun v ↦ by
    have hv : (fun i ↦ fs i v) = Fin.append a v := by
      funext i
      exact Fin.addCases (fun j ↦ by simp [fs]) (fun j ↦ by simp [fs]) i
    rw [hv])

theorem exists_least {P : (Fin 1 → M) → Prop} (hP : ArithDefinable S P)
    (hACA : ModelsACA0 M S) (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] := by
  let A : Set M := {x | P ![x]}
  have hA : A ∈ S := hP.comprehension hACA
  let φ : L2Formula 1 1 := .mem 0 (.var (Fin.last 0))
  have hv (x : M) : φ.Holds (Fin.snoc Fin.elim0 x) (fun _ ↦ A) ↔ P ![x] := by
    simp only [φ, L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, A, Set.mem_ofPred_eq]
  obtain ⟨x, hx, hmin⟩ := exists_least_sigma0 hACA.1.1.1 φ (.mem _ _) Fin.elim0
    (fun _ ↦ A) (fun _ ↦ hA) ((exists_congr hv).mpr hex)
  exact ⟨x, (hv x).mp hx, fun y hy hPy ↦ hmin y hy ((hv y).mpr hPy)⟩

theorem least_predicate {P : (Fin (n + 1) → M) → Prop} (hP : ArithDefinable S P) :
    ArithDefinable S (fun v ↦ P v ∧ ∀ y < v (Fin.last n),
      ¬ P (Fin.snoc (Fin.init v) y)) := by
  let ρ : Fin (n + 1) → Fin ((n + 1) + 1) :=
    Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1))
  have hlt : ArithDefinable S (fun v : Fin ((n + 1) + 1) → M ↦
      v (Fin.last (n + 1)) < v (Fin.last n).castSucc) :=
    ArithDefinable.term_lt (.var (Fin.last (n + 1))) (.var (Fin.last n).castSucc)
  exact (hP.and (hlt.imp (hP.reindex ρ).not).all).congr (fun v ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ not_congr ?_
    have hv : Fin.snoc v y ∘ ρ = Fin.snoc (Fin.init v) y := by
      funext i
      cases i using Fin.lastCases <;> simp [ρ, Fin.init]
    rw [hv])

theorem exists_least_function {P : (Fin (n + 1) → M) → Prop}
    (hP : ArithDefinable S P) (hACA : ModelsACA0 M S)
    (htot : ∀ v : Fin n → M, ∃ x : M, P (Fin.snoc v x)) :
    ∃ f : (Fin n → M) → M, ArithFunction S f ∧
      ∀ v, P (Fin.snoc v (f v)) ∧ ∀ y < f v, ¬ P (Fin.snoc v y) := by
  classical
  have hex (v : Fin n → M) : ∃ x : M,
      P (Fin.snoc v x) ∧ ∀ y < x, ¬ P (Fin.snoc v y) := by
    have hs := (hP.specialize v).exists_least hACA
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using
      hs (by simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using htot v)
  let f : (Fin n → M) → M := fun v ↦ Classical.choose (hex v)
  have hspec (v : Fin n → M) := Classical.choose_spec (hex v)
  refine ⟨f, ?_, hspec⟩
  exact hP.least_predicate.congr (fun v ↦ by
    have hv : Fin.snoc (Fin.init v) (v (Fin.last n)) = v := Fin.snoc_init_self v
    change (P v ∧ ∀ y < v (Fin.last n), ¬ P (Fin.snoc (Fin.init v) y)) ↔
      f (Fin.init v) = v (Fin.last n)
    constructor
    · rintro ⟨hPv, hmin⟩
      rcases lt_trichotomy (f (Fin.init v)) (v (Fin.last n)) with hlt | heq | hgt
      · exact (hmin _ hlt (hspec (Fin.init v)).1).elim
      · exact heq
      · exact ((hspec (Fin.init v)).2 _ hgt (hv.symm ▸ hPv)).elim
    · intro heq
      have h1 := (hspec (Fin.init v)).1
      have h2 := (hspec (Fin.init v)).2
      change P (Fin.snoc (Fin.init v) (f (Fin.init v))) at h1
      change ∀ y < f (Fin.init v), ¬ P (Fin.snoc (Fin.init v) y) at h2
      rw [heq, hv] at h1
      rw [heq] at h2
      exact ⟨h1, h2⟩)

theorem exists_coded_least {R : M → M → Prop}
    (hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (hACA : ModelsACA0 M S) (htot : ∀ x : M, ∃ y : M, R x y) :
    ∃ g : M → M, IsCodedFun M S g ∧
      ∀ x, R x (g x) ∧ ∀ y < g x, ¬ R x y := by
  have ht (v : Fin 1 → M) : ∃ y : M,
      (fun w : Fin 2 → M ↦ R (w 0) (w 1)) (Fin.snoc v y) := by
    simpa [Fin.snoc] using htot (v 0)
  obtain ⟨f, hf, hspec⟩ := hR.exists_least_function hACA ht
  exact ⟨fun x ↦ f ![x], hf.isCodedFun hACA,
    fun x ↦ by simpa [Fin.snoc] using hspec ![x]⟩

theorem exists_coded_choice {R : M → M → Prop}
    (hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (hACA : ModelsACA0 M S) (htot : ∀ x : M, ∃ y : M, R x y) :
    ∃ g : M → M, IsCodedFun M S g ∧ ∀ x, R x (g x) := by
  obtain ⟨g, hg, hspec⟩ := hR.exists_coded_least hACA htot
  exact ⟨g, hg, fun x ↦ (hspec x).1⟩

theorem collection {R : M → M → Prop}
    (hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (hACA : ModelsACA0 M S) (a : M) (htot : ∀ x < a, ∃ y : M, R x y) :
    ∃ b : M, ∀ x < a, ∃ y < b, R x y := by
  let A : Set M := {p | R (mUnpair1 p) (mUnpair2 p)}
  have hdef : ArithDefinable S (fun v : Fin 1 → M ↦ R (mUnpair1 (v 0)) (mUnpair2 (v 0))) := by
    exact (hR.comp ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0)),
      (fun v : Fin 1 → M ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact ArithFunction.mUnpair1_primitive hACA.1.1.1
                  exact ArithFunction.mUnpair2_primitive hACA.1.1.1)).congr (fun _ ↦ Iff.rfl)
  have hA : A ∈ S := hdef.comprehension hACA
  let φ : L2Formula 2 1 := ExpArith.mPairMemFormula 0 (.var 0) (.var 1)
  have hφ : φ.IsSigma 1 := .of_isSigma0 (ExpArith.isSigma0_mPairMemFormula _ _ _)
  have hv (x y : M) : φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 x) y) (fun _ ↦ A) ↔ R x y := by
    simp [φ, ExpArith.holds_mPairMemFormula_iff hACA.1.1.1, L2Term.eval_var,
      Fin.snoc, A, ExpArith.mUnpair1_mPair hACA.1.1.1, ExpArith.mUnpair2_mPair hACA.1.1.1]
  have hB1 : ModelsBSigma 1 M S :=
    ModelsISigma.modelsBSigma_one hACA.1.1.1 hACA.1.2
  obtain ⟨b, hb⟩ := hB1 φ hφ Fin.elim0 (fun _ ↦ A) (fun _ ↦ hA) a
    (fun x hx ↦ (exists_congr (hv x)).mpr (htot x hx))
  exact ⟨b, fun x hx ↦ by
    obtain ⟨y, hy, hφxy⟩ := hb x hx
    exact ⟨y, hy, (hv x y).mp hφxy⟩⟩

end ArithDefinable

theorem modelsBSigma_of_modelsACA0 (hACA : ModelsACA0 M S) (n : ℕ) : ModelsBSigma n M S := by
  intro m k φ _ a A hA b htot
  have hdef : ArithDefinable S (fun v : Fin 2 → M ↦
      φ.Holds (Fin.snoc (Fin.snoc a (v 0)) (v 1)) A) := by
    exact (ArithDefinable.of_formula_params φ a A hA).congr (fun v ↦ by
      have hv : Fin.append a v = Fin.snoc (Fin.snoc a (v 0)) (v 1) := by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [Fin.append_left]
          rw [show Fin.castAdd 2 j = j.castSucc.castSucc by rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
        · fin_cases j <;> simp [Fin.snoc]
      rw [hv])
  exact hdef.collection hACA b htot

theorem modelsRT1Infty_of_modelsACA0 (hACA : ModelsACA0 M S) : ModelsRT1Infty M S :=
  ModelsBSigma.modelsRT1Infty hACA.1.1 (modelsBSigma_of_modelsACA0 hACA 2)

end BoundedHindman
