import Bounded_Hindman.EqualSumsTuple
import Bounded_Hindman.VisitTransfer

/-! Equal sums of visiting times.  First synchronize one word with four
coordinates of a recurrent tuple; then vary the first word while preserving
a common sum.  All density assertions concern initial segments in the model. -/

namespace BoundedHindman

open ExpArith ReindexAction VisitCount

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "X" => WordTree M S 3 2
local notation "σ" => oneSidedShift
local notation "sh" => oneSidedShift.act h

namespace EqualSums

include h in
private theorem syndetic_positive {G : M → Prop}
    (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0)))
    (R : M) (hr : ∀ i, ∃ j ≤ R, G (i+j)) : Positive G := by
  refine ⟨(R+1) + (R+1), fun B ↦ ?_⟩
  let N := (B + (R+1)) + 1
  have hn : R+1 < N := lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
  have hc := syndetic h hG N R hr
  have hpos : 0 < count G N := by
    by_contra hn'
    have hz := le_antisymm (le_of_not_gt hn') zero_le
    rw [hz, zero_add, mul_one] at hc
    exact hn.not_ge hc
  have h1 : 1 ≤ count G N := by simpa only [zero_add] using ExpArith.add_one_le_iff.mpr hpos
  refine ⟨N, lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _), hc.trans ?_⟩
  rw [add_mul (R+1) (R+1), ← mul_add]
  exact mul_le_mul le_rfl (add_le_add le_rfl h1) zero_le zero_le

include h in
private theorem positive_nonempty {G : M → Prop}
    (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0))) (hg : Positive G) :
    ∃ t : M, G t := by
  classical
  by_contra hn
  have hx (i : M) : ¬ G i := fun hi ↦ hn ⟨i, hi⟩
  have hz : ∀ i : M, count G i = 0 := by
    have ha : ArithDefinable S (fun v : Fin 1 → M ↦ count G (v 0) = 0) :=
      (arith_count_fixed h hG (.var 0)).eq (.const 0)
    have hs (i : M) (hi : count G i = 0) : count G (i+1) = 0 := by
      rw [count_succ h hG, ite_eq_right (hx i), hi]
    exact ha.induction h (count_zero h hG) hs
  obtain ⟨K, hK⟩ := hg
  obtain ⟨N, hN, hc⟩ := hK 0
  rw [hz, mul_zero] at hc
  exact hN.not_ge hc

include h in
private theorem shifted_syndetic {G : M → Prop}
    (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0))) (R : M)
    (hr : ∀ i, ∃ j ≤ R, G (i+j)) (d : M) :
    ∃ H : M → Prop, ArithDefinable S (fun v : Fin 1 → M ↦ H (v 0)) ∧ Positive H ∧
      ∀ t, H t → ∃ i, G i ∧ d + i = t := by
  let H := fun t ↦ ∃ i, G i ∧ d + i = t
  have hg : ArithDefinable S (fun v : Fin 2 → M ↦ G (v 1)) := hG.reindex ![1]
  have he : ArithDefinable S (fun v : Fin 2 → M ↦ d + v 1 = v 0) :=
    ((ArithFunction.const d).add (.var 1)).eq (.var 0)
  have hH : ArithDefinable S (fun v : Fin 1 → M ↦ H (v 0)) :=
    (hg.and he).ex.congr (fun v ↦ by simp [H, Fin.snoc])
  refine ⟨H, hH, syndetic_positive h hH (d+R) ?_, fun _ ht ↦ ht⟩
  intro i
  obtain ⟨j, hj, hi⟩ := hr i
  exact ⟨d+j, add_le_add le_rfl hj, i+j, hi, by ac_rfl⟩

private theorem common_hit (T : X) (hinv : T.ForwardInvariant h σ)
    (hret : T.UniformCylinderReturns h σ) (u : M)
    (p : W) (p' q : Fin 4 → W) (hp : T.HasPath p) (hp' : ∀ j, T.HasPath (p' j))
    (he : ∀ j, ReturnEq h T p (p' j))
    {G : M → Prop} (hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0)))
    (hg : Positive G) (l : M) (hl : ∀ t, G t → ∀ j, Hit h u p (q j) l t) :
    ∃ t : M, ∀ j : Fin 4, ∃ i k : M, i+k=t ∧
      NodeAgrees 2 u (sh i (p' j)) ∧ NodeAgrees 2 u (sh k (q j)) := by
  have ht := VisitCount.transfer h T hinv hret u
  obtain ⟨G₀, hG₀, hg₀, hs₀, _, h₀⟩ :=
    ht p _ (q 0) hp (hp' 0) (he 0) G hG hg l (fun t g ↦ hl t g 0)
  obtain ⟨G₁, hG₁, hg₁, hs₁, _, h₁⟩ :=
    ht p _ (q 1) hp (hp' 1) (he 1) G₀ hG₀ hg₀ l (fun t g ↦ hl t (hs₀ t g) 1)
  obtain ⟨G₂, hG₂, hg₂, hs₂, _, h₂⟩ :=
    ht p _ (q 2) hp (hp' 2) (he 2) G₁ hG₁ hg₁ l (fun t g ↦ hl t (hs₀ t (hs₁ t g)) 2)
  obtain ⟨G₃, hG₃, hg₃, hs₃, _, h₃⟩ :=
    ht p _ (q 3) hp (hp' 3) (he 3) G₂ hG₂ hg₂ l
      (fun t g ↦ hl t (hs₀ t (hs₁ t (hs₂ t g))) 3)
  obtain ⟨t, ht₃⟩ := positive_nonempty h hG₃ hg₃
  have ht₂ := hs₃ t ht₃
  have ht₁ := hs₂ t ht₂
  have ht₀ := hs₁ t ht₁
  refine ⟨t, fun j ↦ ?_⟩
  have hh : ∃ L, Hit h u (p' j) (q j) L t := by
    fin_cases j
    · exact ⟨_, h₀ t ht₀⟩
    · exact ⟨_, h₁ t ht₁⟩
    · exact ⟨_, h₂ t ht₂⟩
    · exact ⟨_, h₃ t ht₃⟩
  obtain ⟨_, i, k, _, hsum, hi, hk⟩ := hh
  exact ⟨i, k, hsum, hi, hk⟩

private theorem translate_hit {v w : W} {u t L : M} (ht : t ≤ L)
    (ha : WordAgree v w (L + mUnpair1 u)) (hw : NodeAgrees 2 u (sh t w)) :
    NodeAgrees 2 u (sh t v) := by
  intro i hi
  have hi' : t+i < L + mUnpair1 u :=
    lt_of_le_of_lt (add_le_add ht le_rfl) (by simpa only [add_comm] using add_lt_add_left hi L)
  exact (hw i hi).trans (ha (t+i) hi').symm

end EqualSums

open EqualSums

/-- The two common-sum steps use a recurrent replacement of the second tuple.
One final translate restores all its original coordinates simultaneously. -/
theorem equalSums (T : X) (hinv : T.ForwardInvariant h σ)
    (hret : T.UniformCylinderReturns h σ) (u : M) (hu : T.Live u)
    (a b : Fin 4 → W) (ha : ∀ j, T.HasPath (a j)) (hb : ∀ j, T.HasPath (b j))
    (hra : ∀ j, ReturnEq h T (a 0) (a j)) (hrb : ∀ j, ReturnEq h T (b 0) (b j)) :
    ∃ N : M, ∀ j, ∃ i k : M, i+k=N ∧
      NodeAgrees 2 u (sh i (a j)) ∧ NodeAgrees 2 u (sh k (b j)) := by
  obtain ⟨b', hlim, hrec⟩ := recurrent_tuple h b
  have hb' (j) : T.HasPath (b' j) := by
    intro L
    obtain ⟨d, hd⟩ := hlim L
    obtain ⟨c, hc, hcT⟩ := hinv _ (hb j) d L
    exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hd j i hi)⟩, hcT⟩
  have hrb' (j) : ReturnEq h T (b' 0) (b' j) := by
    refine ReturnEq.limit h (hb' 0) (hb' j) ?_
    intro L
    obtain ⟨d, hd⟩ := hlim L
    exact ⟨_, _, hinv _ (hb 0) d, hinv _ (hb j) d,
      ReturnEq.shift h (hb 0) (hb j) (hrb j) d, hd 0, hd j⟩
  -- Start with the sums of a fixed visit of b'₀ and varying visits of a₀.
  obtain ⟨R, _, hR⟩ := hret u hu.1 (T.exists_path_of_live h hu)
  obtain ⟨k, _, _, hk⟩ := hR _ (hb' 0) 0
  let G := fun n ↦ NodeAgrees 2 u (sh n (a 0))
  have hG : ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0)) :=
    (oneSidedShift.orbitFamily h (a 0)).nodeAgrees_arith h.1.1.1 (.const u) (.var 0)
  have hg (i) : ∃ j ≤ R, G (i+j) := by
    obtain ⟨n, hi, hn, hv⟩ := hR _ (ha 0) i
    obtain ⟨j, rfl⟩ := exists_add_of_le hi.le
    exact ⟨j, le_of_add_le_add_left hn, hv⟩
  obtain ⟨H, hH, hpos, hsum⟩ := shifted_syndetic h hG R hg k
  have Hhits (t) (hh : H t) (_j : Fin 4) : Hit h u (b' 0) (a 0) k t := by
    obtain ⟨i, hi, he⟩ := hsum t hh
    exact ⟨k, i, le_rfl, he, hk, hi⟩
  obtain ⟨N, hN⟩ := common_hit h T hinv hret u (b' 0) b' (fun _ ↦ a 0)
    (hb' 0) hb' hrb' hH hpos k Hhits
  -- All four visits of b' recur after the same shift.  We can therefore
  -- change the other coordinate while retaining a positive set of sums.
  obtain ⟨F, hF, ⟨R', hR'⟩, hshift⟩ := hrec (N + mUnpair1 u)
  obtain ⟨H', hH', hpos', hsum'⟩ := shifted_syndetic h hF R' hR' N
  have Hhits' (t) (hh : H' t) (j : Fin 4) : Hit h u (a 0) (b' j) N t := by
    obtain ⟨n, hn, rfl⟩ := hsum' t hh
    obtain ⟨k', i, he, hb'j, ha₀⟩ := hN j
    have hi : i ≤ N := le_add_self.trans_eq he
    have hk' : k' ≤ N := le_self_add.trans_eq he
    refine ⟨i, k'+n, hi, by rw [← add_assoc, add_comm i k', he], ha₀, ?_⟩
    rw [oneSidedShift.act_add]
    exact translate_hit h hk' (hshift n hn j) hb'j
  obtain ⟨L, hL⟩ := common_hit h T hinv hret u (a 0) a b' (ha 0) ha hra hH' hpos' N Hhits'
  -- Lift just the final finite pattern to the original tuple.
  obtain ⟨d, hd⟩ := hlim (L + mUnpair1 u)
  refine ⟨L+d, fun j ↦ ?_⟩
  obtain ⟨i, k', he, hai, hbk⟩ := hL j
  refine ⟨i, k'+d, by rw [← add_assoc, he], hai, ?_⟩
  rw [oneSidedShift.act_add]
  exact translate_hit h (le_add_self.trans_eq he) (hd j) hbk

end BoundedHindman
