import Bounded_Hindman.NaturalExtension
import Bounded_Hindman.BinaryWords
import Bounded_Hindman.AffineExtraction

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def JointReturns (hACA : ModelsACA0 M S) {r : M}
    (d z : CodedWord M S r) : Prop :=
  ∀ L B : M, ∃ n : M, B < n ∧
    WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA n
      (SignedWords.extend hACA d)) z L ∧
    WordAgree ((SignedWords.positiveShift hACA.1.1.1).act hACA n z) z L

theorem markedReturns_of_joint (hACA : ModelsACA0 M S)
    (d z : CodedWord M S (2 : M)) (hcoh : SignedCoherent z)
    (hjoint : JointReturns hACA d z) :
    MarkedReturns d.toBool (SignedWords.tail hACA 0 1 z).toBool 1 := by
  intro L _ B
  let W := rowBound L 1 + mPair (0 : M) 0 + 1
  obtain ⟨n, hn, hsource, hreturn⟩ := hjoint W (B + 1)
  have hn1 : 1 ≤ n := le_trans (by simpa only [zero_add] using
    (add_le_add zero_le (le_rfl : (1 : M) ≤ 1) : 0 + 1 ≤ B + 1)) (le_of_lt hn)
  let b := modelSub n 1
  have hnb : 1 + b = n := add_modelSub_of_le hn1
  have hb : B < b := by
    apply lt_of_not_ge
    intro hbB
    have hle : n ≤ B + 1 := calc
      n = 1 + b := hnb.symm
      _ ≤ 1 + B := add_le_add le_rfl hbB
      _ = B + 1 := add_comm _ _
    exact (not_le.mpr hn) hle
  refine ⟨b, hb, fun x _ hxL ↦ ?_, ?_⟩
  · have hidx : mPair x 1 < W :=
      (mPair_lt_rowBound_of_le hACA.1.1.1 hxL le_rfl).trans_le
        (le_trans le_self_add (le_of_lt (ExpArith.lt_add_one _)))
    have hs := hsource (mPair x 1) hidx
    rw [SignedWords.extend_shift_pair] at hs
    have hdiff : modelSub (n + x) 1 = b + x :=
      modelSub_eq_of_add (by rw [← hnb, add_assoc])
    rw [hdiff] at hs
    have hval : d (b + x) = SignedWords.tail hACA 0 1 z x := by
      simpa only [SignedWords.tail_apply, zero_add] using hs
    exact congrArg (fun t : M ↦ decide (t = 1)) hval
  · have hidx : mPair (0 : M) 0 < W :=
      lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
    have hr := hreturn (mPair (0 : M) 0) hidx
    rw [ReindexAction.act_apply, SignedWords.positive_idx_pair hACA.1.1.1, zero_add] at hr
    have hshift : z (mPair (b + 2) 1) = z (mPair n 0) := by
      apply hcoh
      rw [← hnb]
      ring
    have hroot : z (mPair (0 : M) 0) = z (mPair 1 1) :=
      hcoh 0 0 1 1 (by ring)
    have hval : SignedWords.tail hACA 0 1 z (b + 2 * 1) =
        SignedWords.tail hACA 0 1 z 1 := by
      simp only [SignedWords.tail_apply, zero_add, mul_one]
      exact hshift.trans (hr.trans hroot)
    exact congrArg (fun t : M ↦ decide (t = 1)) hval

theorem ordinary_solution_of_joint (hACA : ModelsACA0 M S)
    (d z : CodedWord M S (2 : M)) (hcoh : SignedCoherent z)
    (hjoint : JointReturns hACA d z) :
    ∃ H ∈ S, Unbounded H ∧ ∃ e : Bool, Homogeneous d.toBool H e := by
  obtain ⟨H, hH, hHu, hhom⟩ := affine_extraction hACA.1 d.toBool
    (SignedWords.tail hACA 0 1 z).toBool (d.toBool_mem hACA)
    ((SignedWords.tail hACA 0 1 z).toBool_mem hACA) 1 zero_lt_one
    (markedReturns_of_joint hACA d z hcoh hjoint)
  exact ⟨H, hH, hHu, _, hhom⟩

end BoundedHindman
