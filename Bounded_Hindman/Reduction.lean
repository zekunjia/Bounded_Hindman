import Bounded_Hindman.ModelPrinciples
import Bounded_Hindman.TernaryHigh
import Bounded_Hindman.TernaryLowCoding

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem low_image_unbounded
    (hRCA : ModelsRCA0 M S) (A : TernaryReductionData M)
    (hlo : IsCodedFun M S A.lo) (hhi : IsCodedFun M S A.hi)
    (hp : bitSet A.phase ∈ S) (hhi_le : ∀ x, A.hi x ≤ x)
    (f : M → M → Bool) (hf : Stable f)
    {H : Set M} (hHS : H ∈ S) (hU : Unbounded H)
    {e : Bool} (hH : Homogeneous (color A f) H e) :
    ∀ b : M, ∃ x ∈ H, b < A.lo x := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  have hbound (x : M) (hx : x ∈ H) : A.lo x < b + 1 :=
    ExpArith.lt_add_one_iff.mpr (hb x hx)
  apply no_finite_anchors_and_tail_maxima A f hU hH hf
  · intro d
    let Hd : Set M := {x | x ∈ H ∧ A.phase x = d}
    have hHd : Hd ∈ S := phase_part_mem hRCA H hHS A.phase hp d
    obtain ⟨D, hD⟩ := bounded_image_anchors hRCA Hd hHd A.lo hlo (b + 1)
      (fun x hx ↦ hbound x hx.1)
    refine ⟨D, fun y hy hyd ↦ ?_⟩
    obtain ⟨x, hxD, hx, hxy⟩ := hD y ⟨hy, hyd⟩
    exact ⟨x, hx.1, hx.2, hxy, le_of_lt hxD⟩
  · intro d D hne
    let Hd : Set M := {x | x ∈ H ∧ A.phase x = d}
    have hHd : Hd ∈ S := phase_part_mem hRCA H hHS A.phase hp d
    let T : Set M := {x | x ∈ Hd ∧ A.hi D < A.hi x}
    have hT : T ∈ S :=
      coded_function_tail_mem hRCA Hd hHd A.hi hhi hhi_le (A.hi D)
    have hTne : T.Nonempty := by
      obtain ⟨y, hy, hyd, hyD⟩ := hne
      exact ⟨y, ⟨hy, hyd⟩, hyD⟩
    obtain ⟨u, hu, hmax⟩ := bounded_image_has_max hRCA T hT hTne A.lo hlo
      (b + 1) (fun x hx ↦ hbound x hx.1.1)
    exact ⟨u, hu.1.1, hu.1.2, hu.2,
      fun v hv hvd hvD ↦ hmax v ⟨⟨hv, hvd⟩, hvD⟩⟩

theorem modelsDTwo_of_ternary_data
    (hRCA : ModelsRCA0 M S) (A : TernaryReductionData M)
    (hlo : IsCodedFun M S A.lo) (hhi : IsCodedFun M S A.hi)
    (hp : bitSet A.phase ∈ S)
    (hlo_le : ∀ x, A.lo x ≤ x) (hhi_le : ∀ x, A.hi x ≤ x)
    (hHT : ModelsHTTwo M S) : ModelsDTwo M S := by
  intro f hf hstable
  have hc := reduction_color_mem hRCA A f hf hlo hhi hp hlo_le hhi_le
  obtain ⟨H, hHS, hU, e, hH⟩ := hHT (color A f) hc
  have hLow := low_image_unbounded hRCA A hlo hhi hp hhi_le f hstable hHS hU hH
  obtain ⟨d, hd⟩ := exists_unbounded_phase_image H A.lo A.phase hLow
  let Hd : Set M := {x | x ∈ H ∧ A.phase x = d}
  have hHd : Hd ∈ S := phase_part_mem hRCA H hHS A.phase hp d
  have hdLow : ∀ b : M, ∃ x ∈ Hd, b < A.lo x := by
    intro b
    obtain ⟨x, hx, hxd, hbx⟩ := hd b
    exact ⟨x, ⟨hx, hxd⟩, hbx⟩
  obtain ⟨G, hG, hGU, hGimage⟩ :=
    exists_unbounded_coded_subset_of_image hRCA Hd hHd A.lo hlo hlo_le hdLow
  refine ⟨G, hG, hGU, Bool.xor e d, fun a ha ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ := hGimage a ha
  obtain ⟨t, ht⟩ := limit_color_of_member A f hH hstable hLow hx.1
  refine ⟨t, fun s hs ↦ ?_⟩
  simpa only [hxa, hx.2] using ht s hs

theorem low_le_high (hRCA : ModelsRCA0 M S)
    (p : TernaryPowerData M) (hp : IsCodedFun M S p.pow3)
    {x : M} (hx : 0 < x) :
    low hRCA p hp x ≤ high p hRCA hp x := by
  obtain ⟨q, hq⟩ := (low_spec hRCA p hp hx).2.1
  have hlower : p.pow3 (low hRCA p hp x) ≤ x :=
    (powerDivides_bounds p hx hq).1
  have hupper := (high_bounds p hRCA hp hx).2
  by_contra hn
  have hnext : high p hRCA hp x + 1 ≤ low hRCA p hp x :=
    ExpArith.add_one_le_iff.mpr (not_le.mp hn)
  exact (not_lt_of_ge ((p.pow3_strictMono.monotone hnext).trans hlower)) hupper

noncomputable def ternaryReductionData (hRCA : ModelsRCA0 M S) :
    TernaryReductionData M := by
  let p := ternaryPowerData hRCA
  have hp : IsCodedFun M S p.pow3 := isCodedFun_ternaryPowerData hRCA
  exact {
    lo := low hRCA p hp
    hi := high p hRCA hp
    phase := lowPhase hRCA p hp
    hi_mono := high_mono p hRCA hp
    hi_cofinal := high_cofinal p hRCA hp
    lo_le_hi := low_le_high hRCA p hp
    same_lo_add := low_same_add hRCA p hp
    add_low_of_lt := low_add_of_lt hRCA p hp
    hi_add_cases := high_add_cases p hRCA hp }

theorem modelsDTwo_of_modelsHTTwo
    (hRCA : ModelsRCA0 M S) (hHT : ModelsHTTwo M S) : ModelsDTwo M S := by
  let p := ternaryPowerData hRCA
  have hp : IsCodedFun M S p.pow3 := isCodedFun_ternaryPowerData hRCA
  exact modelsDTwo_of_ternary_data hRCA (ternaryReductionData hRCA)
    (low_isCodedFun hRCA p hp) (isCodedFun_high p hRCA hp)
    (lowPhase_bitSet_mem hRCA p hp) (low_le hRCA p hp)
    (high_le p hRCA hp) hHT

end BoundedHindman
