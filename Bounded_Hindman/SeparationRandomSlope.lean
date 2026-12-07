import Papers.arxiv_2402_08247.LeftmostRandomness
import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
import PaperLib.Logic.ReverseMathematics.TuringIdeal

namespace BoundedHindman.Separation

open Computability Filter
open scoped Topology

private theorem computable_rat_sum_range {f : ℕ → ℕ → ℚ}
    (hf : Computable₂ f) :
    Computable (fun s ↦ ∑ i ∈ Finset.range s, f s i) := by
  have hrec := Computable.nat_rec (α := ℕ) Computable.id
    (Computable.const (0 : ℚ))
    (computable_rat_add.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun s ↦ ?_
  suffices ∀ n : ℕ, Nat.rec (0 : ℚ) (fun i a ↦ a + f s i) n =
      ∑ i ∈ Finset.range n, f s i by exact this s
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Finset.sum_range_succ]

theorem exists_random_approximable_slope :
    ∃ (α : ℝ) (r : ℕ → ℚ),
      IsRealMartinLofRandom α ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      Computable r ∧ Tendsto (fun s ↦ (r s : ℝ)) atTop (𝓝 α) := by
  obtain ⟨X, hX, hleft⟩ :=
    Papers.arxiv_2402_08247.exists_isMartinLofRandom_and_isLeftCESeq
  obtain ⟨_, b, hb, _, _, hlim⟩ := hleft
  have hb' : Computable₂ b := computableIn_empty_oracle_iff.mp hb
  have hb0 : Computable (fun p : ℕ × ℕ ↦ b p.1 p.2) := hb'
  have ht0 : Computable (fun p : ℕ × ℕ ↦
      bif b p.1 p.2 then (1 / 2 : ℚ) ^ (p.2 + 1) else 0) :=
    Computable.cond hb0
      (computable_rat_pow.comp (Computable.const (1 / 2 : ℚ))
        (Computable.succ.comp Computable.snd)) (Computable.const (0 : ℚ))
  have ht : Computable (fun p : ℕ × ℕ ↦ if b p.1 p.2 then (1 / 2 : ℚ) ^ (p.2 + 1) else 0) := by
    apply ht0.of_eq
    intro p
    cases b p.1 p.2 <;> rfl
  have hr : Computable (Papers.arxiv_2402_08247.dyadicRatApprox b) :=
    computable_rat_sum_range ht
  have heq : Papers.arxiv_2402_08247.cantorRealVal X = binarySeqToReal X := by
    simp only [Papers.arxiv_2402_08247.cantorRealVal_def, binarySeqToReal_def, one_div]
  have hrand := isRealMartinLofRandom_binarySeqToReal_iff.mpr hX
  have hirr := hrand.irrational
  refine ⟨binarySeqToReal X, Papers.arxiv_2402_08247.dyadicRatApprox b,
    hrand, ?_, hr, heq ▸ hlim⟩
  exact ⟨lt_of_le_of_ne (binarySeqToReal_nonneg X) (Ne.symm hirr.ne_zero),
    lt_of_le_of_ne (binarySeqToReal_le_one X) hirr.ne_one⟩

end BoundedHindman.Separation
