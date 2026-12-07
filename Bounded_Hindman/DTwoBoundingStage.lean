import Bounded_Hindman.DTwoLatest
import Bounded_Hindman.DTwoKeyFormula
import Bounded_Hindman.DTwoBoundingPermutationDefs

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def labelRangeFormula {m : ℕ} (tk tw tp : L2Term m) : L2Formula m 1 :=
  .bdAllLt tk (.bdExLt tk.lift
    (seqAtEqFormula tw.lift.lift tp.lift.lift
      (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))

theorem isSigma0_labelRangeFormula {m : ℕ} (tk tw tp : L2Term m) :
    (labelRangeFormula tk tw tp).IsSigma0 :=
  .bdAllLt _ (.bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _))

theorem holds_labelRangeFormula_iff (hI0 : ModelsISigma 0 M S)
    {m : ℕ} (tk tw tp : L2Term m) (v : Fin m → M) (P : Fin 1 → Set M) :
    (labelRangeFormula tk tw tp).Holds v P ↔
      ∀ j < tk.eval v, seqAt (tw.eval v) (tp.eval v) j < tk.eval v := by
  simp only [labelRangeFormula, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    holds_seqAtEqFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h j hj
    obtain ⟨i, hi, heq⟩ := h j hj
    simpa only [heq] using hi
  · intro h j hj
    exact ⟨_, h j hj, rfl⟩

def labelOntoFormula {m : ℕ} (tk tw tp : L2Term m) : L2Formula m 1 :=
  .bdAllLt tk (.bdExLt tk.lift
    (seqAtEqFormula tw.lift.lift tp.lift.lift
      (.var (Fin.last (m + 1))) (.var (Fin.last m).castSucc)))

theorem isSigma0_labelOntoFormula {m : ℕ} (tk tw tp : L2Term m) :
    (labelOntoFormula tk tw tp).IsSigma0 :=
  .bdAllLt _ (.bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _))

theorem holds_labelOntoFormula_iff (hI0 : ModelsISigma 0 M S)
    {m : ℕ} (tk tw tp : L2Term m) (v : Fin m → M) (P : Fin 1 → Set M) :
    (labelOntoFormula tk tw tp).Holds v P ↔
      ∀ i < tk.eval v, ∃ j < tk.eval v,
        seqAt (tw.eval v) (tp.eval v) j = i := by
  simp only [labelOntoFormula, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    holds_seqAtEqFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]

def keyDigitGraphFormula {m : ℕ}
    (tk tw ts tp tj ty : L2Term m) : L2Formula m 1 :=
  .bdExLt tk (.and
    (seqAtEqFormula tw.lift tp.lift tj.lift (.var (Fin.last m)))
    (keyGraphFormula (.var (Fin.last m)) ts.lift ty.lift))

theorem isSigma0_keyDigitGraphFormula {m : ℕ}
    (tk tw ts tp tj ty : L2Term m) :
    (keyDigitGraphFormula tk tw ts tp tj ty).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (isSigma0_keyGraphFormula _ _ _))

theorem holds_keyDigitGraphFormula_iff (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) {m : ℕ} (tk tw ts tp tj ty : L2Term m) (v : Fin m → M) :
    (keyDigitGraphFormula tk tw ts tp tj ty).Holds v
      ![codedGraph (fun p ↦ key (mUnpair1 p) (mUnpair2 p))] ↔
      seqAt (tw.eval v) (tp.eval v) (tj.eval v) < tk.eval v ∧
      key (seqAt (tw.eval v) (tp.eval v) (tj.eval v)) (ts.eval v) = ty.eval v := by
  simp only [keyDigitGraphFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqAtEqFormula_iff hI0, holds_keyGraphFormula_iff hI0 key,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨i, hi, heq, hkey⟩
    exact ⟨by simpa only [heq] using hi, by simpa only [heq] using hkey⟩
  · rintro ⟨hi, hkey⟩
    exact ⟨_, hi, rfl, hkey⟩

def keyDigitLtFormula {m : ℕ}
    (tk tw ts tp ti tj : L2Term m) : L2Formula m 1 :=
  .bdExLe (keyBoundTerm tk ts) (.bdExLe (keyBoundTerm tk.lift ts.lift) (.and
    (keyDigitGraphFormula tk.lift.lift tw.lift.lift ts.lift.lift tp.lift.lift
      ti.lift.lift (.var (Fin.last m).castSucc))
    (.and
      (keyDigitGraphFormula tk.lift.lift tw.lift.lift ts.lift.lift tp.lift.lift
        tj.lift.lift (.var (Fin.last (m + 1))))
      (.lt (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))))))

theorem isSigma0_keyDigitLtFormula {m : ℕ}
    (tk tw ts tp ti tj : L2Term m) :
    (keyDigitLtFormula tk tw ts tp ti tj).IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_keyDigitGraphFormula _ _ _ _ _ _)
    (.and (isSigma0_keyDigitGraphFormula _ _ _ _ _ _) (.lt _ _))))

theorem holds_keyDigitLtFormula_iff (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) {m : ℕ} (tk tw ts tp ti tj : L2Term m) (v : Fin m → M)
    (hbound : ∀ i < tk.eval v,
      key i (ts.eval v) ≤ (tk.eval v + ts.eval v) * (tk.eval v + ts.eval v + 1) +
        2 * ts.eval v) :
    (keyDigitLtFormula tk tw ts tp ti tj).Holds v
      ![codedGraph (fun p ↦ key (mUnpair1 p) (mUnpair2 p))] ↔
      seqAt (tw.eval v) (tp.eval v) (ti.eval v) < tk.eval v ∧
      seqAt (tw.eval v) (tp.eval v) (tj.eval v) < tk.eval v ∧
      key (seqAt (tw.eval v) (tp.eval v) (ti.eval v)) (ts.eval v) <
        key (seqAt (tw.eval v) (tp.eval v) (tj.eval v)) (ts.eval v) := by
  simp only [keyDigitLtFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_keyDigitGraphFormula_iff hI0 key, L2Formula.holds_lt,
    eval_keyBoundTerm, L2Term.eval_lift, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨a, _, b, _, ⟨hi, ha⟩, ⟨hj, hb⟩, hab⟩
    exact ⟨hi, hj, by simpa only [ha, hb] using hab⟩
  · rintro ⟨hi, hj, hij⟩
    exact ⟨_, hbound _ hi, _, hbound _ hj, ⟨hi, rfl⟩, ⟨hj, rfl⟩, hij⟩

def keyPermutationFormula {m : ℕ} (tk tw ts tp : L2Term m) : L2Formula m 1 :=
  .and (.lt tp (.exp2 (.mul tw tk))) (.and
    (labelRangeFormula tk tw tp) (.and (labelOntoFormula tk tw tp)
      (.bdAllLt tk (.bdAllLt tk.lift (.imp
        (.lt (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1))))
        (keyDigitLtFormula tk.lift.lift tw.lift.lift ts.lift.lift tp.lift.lift
          (.var (Fin.last (m + 1))) (.var (Fin.last m).castSucc)))))))

theorem isSigma0_keyPermutationFormula {m : ℕ} (tk tw ts tp : L2Term m) :
    (keyPermutationFormula tk tw ts tp).IsSigma0 :=
  .and (.lt _ _) (.and (isSigma0_labelRangeFormula _ _ _)
    (.and (isSigma0_labelOntoFormula _ _ _)
      (.bdAllLt _ (.bdAllLt _ (.imp (.lt _ _) (isSigma0_keyDigitLtFormula _ _ _ _ _ _))))))

theorem holds_keyPermutationFormula_iff (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) {m : ℕ} (tk tw ts tp : L2Term m) (v : Fin m → M)
    (hbound : ∀ i < tk.eval v,
      key i (ts.eval v) ≤ (tk.eval v + ts.eval v) * (tk.eval v + ts.eval v + 1) +
        2 * ts.eval v) :
    (keyPermutationFormula tk tw ts tp).Holds v
      ![codedGraph (fun p ↦ key (mUnpair1 p) (mUnpair2 p))] ↔
      IsKeyPermutation key (tk.eval v) (tw.eval v) (ts.eval v) (tp.eval v) := by
  simp only [keyPermutationFormula, L2Formula.holds_and, L2Formula.holds_lt,
    L2Term.eval_exp2, L2Term.eval_mul, holds_labelRangeFormula_iff hI0,
    holds_labelOntoFormula_iff hI0, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
    L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
  have hcmp (j l : M) :
      (keyDigitLtFormula tk.lift.lift tw.lift.lift ts.lift.lift tp.lift.lift
        (.var (Fin.last (m + 1))) (.var (Fin.last m).castSucc)).Holds
          (Fin.snoc (Fin.snoc v j) l)
          ![codedGraph (fun p ↦ key (mUnpair1 p) (mUnpair2 p))] ↔
        seqAt (tw.eval v) (tp.eval v) l < tk.eval v ∧
        seqAt (tw.eval v) (tp.eval v) j < tk.eval v ∧
        key (seqAt (tw.eval v) (tp.eval v) l) (ts.eval v) <
          key (seqAt (tw.eval v) (tp.eval v) j) (ts.eval v) := by
    simpa only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
      using holds_keyDigitLtFormula_iff hI0 key tk.lift.lift tw.lift.lift ts.lift.lift
        tp.lift.lift (.var (Fin.last (m + 1))) (.var (Fin.last m).castSucc)
        (Fin.snoc (Fin.snoc v j) l) (by simpa only [L2Term.eval_lift] using hbound)
  constructor
  · rintro ⟨hp, hdigits, honto, hdesc⟩
    refine ⟨hp, hdigits, honto, fun j l hjl hl ↦ ?_⟩
    exact ((hcmp j l).mp (hdesc j (hjl.trans hl) l hl hjl)).2.2
  · intro h
    refine ⟨h.code_lt, h.digit_lt, h.onto, fun j hj l hl hjl ↦ ?_⟩
    exact (hcmp j l).mpr ⟨h.digit_lt l hl, h.digit_lt j hj, h.descending j l hjl hl⟩

def leastKeyPermutationFormula {m : ℕ} (tk tw ts tp : L2Term m) : L2Formula m 1 :=
  .and (keyPermutationFormula tk tw ts tp)
    (.bdAllLt tp (.not (keyPermutationFormula tk.lift tw.lift ts.lift (.var (Fin.last m)))))

theorem isSigma0_leastKeyPermutationFormula {m : ℕ} (tk tw ts tp : L2Term m) :
    (leastKeyPermutationFormula tk tw ts tp).IsSigma0 :=
  .and (isSigma0_keyPermutationFormula _ _ _ _)
    (.bdAllLt _ (.not (isSigma0_keyPermutationFormula _ _ _ _)))

theorem holds_leastKeyPermutationFormula_iff (hI0 : ModelsISigma 0 M S)
    (key : M → M → M) {m : ℕ} (tk tw ts tp : L2Term m) (v : Fin m → M)
    (hbound : ∀ i < tk.eval v,
      key i (ts.eval v) ≤ (tk.eval v + ts.eval v) * (tk.eval v + ts.eval v + 1) +
        2 * ts.eval v) :
    (leastKeyPermutationFormula tk tw ts tp).Holds v
      ![codedGraph (fun p ↦ key (mUnpair1 p) (mUnpair2 p))] ↔
      IsKeyPermutation key (tk.eval v) (tw.eval v) (ts.eval v) (tp.eval v) ∧
        ∀ q < tp.eval v, ¬ IsKeyPermutation key (tk.eval v) (tw.eval v) (ts.eval v) q := by
  simp only [leastKeyPermutationFormula, L2Formula.holds_and,
    L2Formula.holds_bdAllLt, L2Formula.holds_not]
  rw [holds_keyPermutationFormula_iff hI0 key _ _ _ _ _ hbound]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro _
  apply not_congr
  simpa only [L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last]
    using holds_keyPermutationFormula_iff hI0 key tk.lift tw.lift ts.lift
      (.var (Fin.last m)) (Fin.snoc v q) (by simpa only [L2Term.eval_lift] using hbound)

theorem exists_coded_key_permutations (hRCA : ModelsRCA0 M S)
    {k : M} (D : BoundedKeyApproximation M S k) (w : M)
    (hExists : ∀ s, ∃ P, IsKeyPermutation D.key k w s P) :
    ∃ P : M → M, IsCodedFun M S P ∧ ∀ s, IsKeyPermutation D.key k w s (P s) := by
  classical
  let φ : L2Formula 4 1 := keyPermutationFormula (.var 0) (.var 1) (.var 2) (.var 3)
  let A : Set M := codedGraph (fun p ↦ D.key (mUnpair1 p) (mUnpair2 p))
  have hsets : ∀ i : Fin 1, (![A] : Fin 1 → Set M) i ∈ S := by
    intro i
    fin_cases i
    exact D.key_coded
  have hev (s p : M) : φ.Holds (Fin.snoc ![k,w,s] p) ![A] ↔
      IsKeyPermutation D.key k w s p :=
    holds_keyPermutationFormula_iff hRCA.1.1 D.key _ _ _ _ _ (fun i hi ↦ D.key_bound i hi s)
  have hleast (s : M) : ∃ p, IsKeyPermutation D.key k w s p ∧
      ∀ q < p, ¬ IsKeyPermutation D.key k w s q := by
    obtain ⟨p, hp, hmin⟩ := exists_least_sigma0 hRCA.1.1 φ
      (isSigma0_keyPermutationFormula _ _ _ _) ![k,w,s] ![A] hsets
      (by obtain ⟨p, hp⟩ := hExists s; exact ⟨p, (hev s p).mpr hp⟩)
    exact ⟨p, (hev s p).mp hp, fun q hq h ↦ hmin q hq ((hev s q).mpr h)⟩
  choose P hP using hleast
  refine ⟨P, ?_, fun s ↦ (hP s).1⟩
  apply hRCA.1.isCodedFun_of_isSigma0
    (leastKeyPermutationFormula (.var 0) (.var 1) (.var 2) (.var 3))
    (isSigma0_leastKeyPermutationFormula _ _ _ _) ![k,w] ![A] hsets
  intro s p
  change (leastKeyPermutationFormula (.var 0) (.var 1) (.var 2) (.var 3)).Holds
    (Fin.snoc (Fin.snoc ![k,w] s) p) ![A] ↔ P s = p
  rw [holds_leastKeyPermutationFormula_iff hRCA.1.1 D.key
    (.var 0) (.var 1) (.var 2) (.var 3) (Fin.snoc (Fin.snoc ![k,w] s) p)
    (fun i hi ↦ D.key_bound i hi s)]
  change (IsKeyPermutation D.key k w s p ∧
    ∀ q < p, ¬ IsKeyPermutation D.key k w s q) ↔ P s = p
  constructor
  · intro hp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hp.2 (P s) hlt (hP s).1
    · exact (hP s).2 p hgt hp.1
  · intro heq
    simpa only [heq] using hP s

end BoundedHindman.DTwoBounding
