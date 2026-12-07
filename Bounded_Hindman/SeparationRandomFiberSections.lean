import Bounded_Hindman.SeparationRandomFiberEffective

namespace BoundedHindman.Separation

open Set Filter Topology MeasureTheory Computability Effective
open scoped ENNReal

set_option maxHeartbeats 1000000

abbrev ProductRectangle := ℚ × ℚ × List Bool

def productRectangleSet (p : ProductRectangle) : Set (ℝ × (ℕ → Bool)) :=
  Ioo (p.1 : ℝ) (p.2.1 : ℝ) ×ˢ PiNat.wordCylinder p.2.2

def IsUniformProductOpen (U : ℕ → Set (ℝ × (ℕ → Bool))) : Prop :=
  ∃ R : ℕ × ProductRectangle → Prop, REPred R ∧
    ∀ m, U m = ⋃ (p : ProductRectangle) (_ : R (m, p)), productRectangleSet p

theorem IsUniformProductOpen.isOpen {U : ℕ → Set (ℝ × (ℕ → Bool))}
    (hU : IsUniformProductOpen U) (m : ℕ) : IsOpen (U m) := by
  obtain ⟨R, _, hR⟩ := hU
  rw [hR]
  exact isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦
    isOpen_Ioo.prod (PiNat.isOpen_wordCylinder _)

theorem IsUniformProductOpen.measurableSet {U : ℕ → Set (ℝ × (ℕ → Bool))}
    (hU : IsUniformProductOpen U) (m : ℕ) : MeasurableSet (U m) :=
  (hU.isOpen m).measurableSet

theorem IsUniformProductOpen.tail {U : ℕ → Set (ℝ × (ℕ → Bool))}
    (hU : IsUniformProductOpen U) (J : ℕ → ℕ) (hJ : Computable J) :
    IsUniformProductOpen (fun m ↦ ⋃ j ≥ J m, U j) := by
  obtain ⟨R, hR, hU⟩ := hU
  let P : ℕ × ProductRectangle → Prop :=
    fun x ↦ ∃ j : ℕ, R (j, x.2) ∧ J x.1 ≤ j
  have hRP : REPred (fun x : (ℕ × ProductRectangle) × ℕ ↦ R (x.2, x.1.2)) :=
    re_comp hR (Computable.snd.pair (Computable.snd.comp Computable.fst))
  have hJP : ComputablePred (fun x : (ℕ × ProductRectangle) × ℕ ↦ J x.1.1 ≤ x.2) :=
    cp_comp Primrec.nat_le.computablePred
      ((hJ.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
  refine ⟨P, re_exists (re_and_cp hRP hJP), ?_⟩
  intro m
  ext x
  simp only [mem_iUnion, hU, P]
  constructor
  · rintro ⟨j, hj, p, hp, hx⟩
    exact ⟨p, ⟨j, hp, hj⟩, hx⟩
  · rintro ⟨p, ⟨j, hp, hj⟩, hx⟩
    exact ⟨j, hj, p, hp, hx⟩

private theorem exists_list_measure_gt {ι X : Type*} [Countable ι]
    [MeasurableSpace X] (μ : Measure X) (A : ι → Set X) {t : ℝ≥0∞}
    (ht : t < μ (⋃ i, A i)) :
    ∃ L : List ι, t < μ (⋃ i ∈ L, A i) := by
  let F : List ι → Set X := fun L ↦ ⋃ i ∈ L, A i
  have hd : Directed (· ⊆ ·) F := by
    intro L K
    refine ⟨L ++ K, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, List.mem_append_left K hi, hxi⟩
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, List.mem_append_right L hi, hxi⟩
  have heq : (⋃ L, F L) = ⋃ i, A i := by
    ext x
    simp only [F, mem_iUnion]
    constructor
    · rintro ⟨L, i, _, hxi⟩
      exact ⟨i, hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨[i], i, by simp, hxi⟩
  rw [← heq, hd.measure_iUnion] at ht
  exact lt_iSup_iff.mp ht

private theorem section_measure_gt_iff {R : ℕ × ProductRectangle → Prop}
    (m : ℕ) (β : ℝ) (t : ℝ≥0∞) :
    t < fairCoinMeasure {X | (β, X) ∈
      ⋃ (p : ProductRectangle) (_ : R (m, p)), productRectangleSet p} ↔
    ∃ L : List ProductRectangle,
      (∀ p ∈ L, R (m, p) ∧ β ∈ Ioo (p.1 : ℝ) (p.2.1 : ℝ)) ∧
      t < fairCoinMeasure (⋃ σ ∈ L.map (fun p ↦ p.2.2), PiNat.wordCylinder σ) := by
  classical
  let Good := {p : ProductRectangle // R (m, p) ∧ β ∈ Ioo (p.1 : ℝ) (p.2.1 : ℝ)}
  have heq : {X | (β, X) ∈ ⋃ (p : ProductRectangle) (_ : R (m, p)), productRectangleSet p} =
      ⋃ p : Good, PiNat.wordCylinder p.1.2.2 := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, productRectangleSet, mem_prod]
    constructor
    · rintro ⟨p, hp, hβ, hX⟩
      exact ⟨⟨p, hp, hβ⟩, hX⟩
    · rintro ⟨p, hX⟩
      exact ⟨p.1, p.2.1, p.2.2, hX⟩
  constructor
  · intro ht
    rw [heq] at ht
    obtain ⟨L, hL⟩ := exists_list_measure_gt fairCoinMeasure
      (fun p : Good ↦ PiNat.wordCylinder p.1.2.2) ht
    refine ⟨L.map Subtype.val, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact a.2
    · convert hL using 2
      ext X
      simp only [List.map_map, mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨σ, ⟨p, hp, rfl⟩, hX⟩
        exact ⟨p, hp, hX⟩
      · rintro ⟨p, hp, hX⟩
        exact ⟨p.1.2.2, ⟨p, hp, rfl⟩, hX⟩
  · rintro ⟨L, hL, ht⟩
    apply lt_of_lt_of_le ht (measure_mono ?_)
    intro X hX
    obtain ⟨σ, hσ, hXσ⟩ := mem_iUnion₂.mp hX
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ
    exact mem_iUnion₂.mpr ⟨p, (hL p hp).1, (hL p hp).2, hXσ⟩

private theorem exists_rational_window (β : ℝ) (L : List ProductRectangle)
    (hL : ∀ p ∈ L, β ∈ Ioo (p.1 : ℝ) (p.2.1 : ℝ)) :
    ∃ a b : ℚ, β ∈ Ioo (a : ℝ) (b : ℝ) ∧
      ∀ p ∈ L, p.1 ≤ a ∧ b ≤ p.2.1 := by
  induction L with
  | nil =>
    obtain ⟨a, ha⟩ := exists_rat_btwn (show β - 1 < β by linarith)
    obtain ⟨b, hb⟩ := exists_rat_btwn (show β < β + 1 by linarith)
    exact ⟨a, b, ⟨ha.2, hb.1⟩, by simp⟩
  | cons p L ih =>
    obtain ⟨a, b, hab, hrest⟩ := ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    have hp := hL p List.mem_cons_self
    refine ⟨max a p.1, min b p.2.1, ?_, ?_⟩
    · simpa only [mem_Ioo, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff] using
        And.intro (And.intro hab.1 hp.1) (And.intro hab.2 hp.2)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨le_max_right _ _, min_le_right _ _⟩
      · exact ⟨(hrest q hq).1.trans (le_max_left _ _),
          (min_le_left _ _).trans (hrest q hq).2⟩

private theorem re_all_list_param {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : REPred P) :
    REPred (fun x : α × List β ↦ ∀ b ∈ x.2, P (x.1, b)) := by
  have hc : Computable (fun x : α × List β ↦ x.2.map (fun b ↦ (x.1, b))) :=
    Computable.list_map Computable.snd
      ((Computable.fst.comp Computable.fst).pair Computable.snd).to₂
  exact (re_comp (re_all_list hP) hc).of_eq fun x ↦ by simp

private def sectionIntervalPred (R : ℕ × ProductRectangle → Prop)
    (x : ℕ × ℚ × ℚ) : Prop :=
  ∃ L : List ProductRectangle,
    (∀ p ∈ L, R (x.1, p) ∧ p.1 ≤ x.2.1 ∧ x.2.2 ≤ p.2.1) ∧
    finCylinderMeasureLeTwoPowInv (L.map (fun p ↦ p.2.2)) x.1 = false

private theorem re_sectionIntervalPred {R : ℕ × ProductRectangle → Prop} (hR : REPred R) :
    REPred (sectionIntervalPred R) := by
  let P : (ℕ × ℚ × ℚ) × ProductRectangle → Prop := fun x ↦
    R (x.1.1, x.2) ∧ x.2.1 ≤ x.1.2.1 ∧ x.1.2.2 ≤ x.2.2.1
  have hRP : REPred (fun x : (ℕ × ℚ × ℚ) × ProductRectangle ↦ R (x.1.1, x.2)) :=
    re_comp hR ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hleft : ComputablePred (fun x : (ℕ × ℚ × ℚ) × ProductRectangle ↦ x.2.1 ≤ x.1.2.1) :=
    cp_comp computablePred_rat_le ((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst)))
  have hright : ComputablePred (fun x : (ℕ × ℚ × ℚ) × ProductRectangle ↦ x.1.2.2 ≤ x.2.2.1) :=
    cp_comp computablePred_rat_le ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have hP : REPred P := re_and_cp hRP (hleft.and hright)
  have hL := re_all_list_param hP
  have hmap : Computable (fun x : (ℕ × ℚ × ℚ) × List ProductRectangle ↦
      x.2.map (fun p ↦ p.2.2)) :=
    Computable.list_map Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.snd)).to₂
  have htest : Computable (fun x : (ℕ × ℚ × ℚ) × List ProductRectangle ↦
      finCylinderMeasureLeTwoPowInv (x.2.map (fun p ↦ p.2.2)) x.1.1) :=
    primrec_finCylinderMeasureLeTwoPowInv.to_comp.comp hmap
      (Computable.fst.comp Computable.fst)
  have hfalse : ComputablePred (fun x : (ℕ × ℚ × ℚ) × List ProductRectangle ↦
      finCylinderMeasureLeTwoPowInv (x.2.map (fun p ↦ p.2.2)) x.1.1 = false) :=
    cp_comp Primrec.eq.computablePred (htest.pair (Computable.const false))
  exact re_exists (re_and_cp hL hfalse)

private theorem finite_cylinders_gt_iff (L : List (List Bool)) (m : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ m < fairCoinMeasure (⋃ σ ∈ L, PiNat.wordCylinder σ) ↔
      finCylinderMeasureLeTwoPowInv L m = false := by
  rw [Bool.eq_false_iff]
  change _ ↔ ¬ (finCylinderMeasureLeTwoPowInv L m = true)
  rw [finCylinderMeasureLeTwoPowInv_eq_true_iff]
  exact not_le.symm

theorem IsUniformProductOpen.sectionMeasure {U : ℕ → Set (ℝ × (ℕ → Bool))}
    (hU : IsUniformProductOpen U) :
    IsUniformCEOpenRealSeq (fun m ↦
      {β | (2 : ℝ≥0∞)⁻¹ ^ m < fairCoinMeasure {X | (β, X) ∈ U m}}) := by
  obtain ⟨R, hR, hU⟩ := hU
  refine ⟨sectionIntervalPred R, re_sectionIntervalPred hR, ?_⟩
  intro m
  ext β
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hβ
    rw [hU m] at hβ
    obtain ⟨L, hL, hmass⟩ := (section_measure_gt_iff m β _).mp hβ
    obtain ⟨a, b, hab, hsub⟩ := exists_rational_window β L (fun p hp ↦ (hL p hp).2)
    refine ⟨(a, b), ⟨L, ?_, (finite_cylinders_gt_iff _ m).mp hmass⟩, hab⟩
    intro p hp
    exact ⟨(hL p hp).1, hsub p hp⟩
  · rintro ⟨⟨a, b⟩, ⟨L, hL, hmass⟩, hab⟩
    rw [hU m]
    apply (section_measure_gt_iff m β _).mpr
    refine ⟨L, ?_, (finite_cylinders_gt_iff _ m).mpr hmass⟩
    intro p hp
    have hpa : (p.1 : ℝ) ≤ a := by exact_mod_cast (hL p hp).2.1
    have hbp : (b : ℝ) ≤ p.2.1 := by exact_mod_cast (hL p hp).2.2
    exact ⟨(hL p hp).1, hpa.trans_lt hab.1, hab.2.trans_le hbp⟩

end BoundedHindman.Separation
