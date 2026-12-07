import Bounded_Hindman.SeparationRandomFiberEvents
import Bounded_Hindman.SeparationRandomFiberNull
import Bounded_Hindman.SeparationOracleCylinders

namespace BoundedHindman.Separation

open Set Filter Topology MeasureTheory Computability Effective
open TauCeti.Oracle.Single
open scoped ENNReal

set_option maxHeartbeats 1000000

private lemma re_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : REPred P) (hQ : REPred Q) : REPred (fun a ↦ P a ∧ Q a) := by
  refine (hP.bind (hQ.comp Computable.fst).to₂).of_eq fun a ↦ Part.ext fun u ↦ ?_
  cases u
  simp

private lemma cp_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) : ComputablePred (fun a ↦ P a ∧ Q a) := by
  classical
  have h := Primrec.and.to_comp.comp hP.decide hQ.decide
  exact (h.of_eq fun a ↦ by simp).computablePred

private theorem computablePred_pairwise_lt :
    ComputablePred (fun A : List ℕ ↦ A.Pairwise (· < ·)) := by
  let test : List ℕ → Bool := fun A ↦ (List.range A.length).all fun i ↦
    (List.range A.length).all fun j ↦ decide (i < j → A.getD i 0 < A.getD j 0)
  have hgeti : Primrec (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1.getD p.1.2 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hgetj : Primrec (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1.getD p.2 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hp : Primrec (fun p : (List ℕ × ℕ) × ℕ ↦
      decide (p.1.2 < p.2 → p.1.1.getD p.1.2 0 < p.1.1.getD p.2 0)) := by
    have hn : PrimrecPred (fun p : (List ℕ × ℕ) × ℕ ↦ ¬ p.1.2 < p.2) :=
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).not
    have hc := Primrec.nat_lt.comp hgeti hgetj
    exact (hn.or hc).decide.of_eq fun p ↦ by simp [imp_iff_not_or]
  have ht : Primrec test :=
    Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
      (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hp.to₂).to₂
  have heq (A : List ℕ) : test A = true ↔ A.Pairwise (· < ·) := by
    simp only [test, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hij
      simpa [List.getD_eq_getElem?_getD, hi, hj] using h i hi j hj hij
    · intro h i hi j hj hij
      simpa [List.getD_eq_getElem?_getD, hi, hj] using h i j hi hj hij
  exact ((Primrec.eq.comp ht (Primrec.const true)).computablePred).of_eq heq

def energyThreshold (j : ℕ) : ℚ :=
  (sampleSize j : ℚ)^2 * ((2 : ℚ)⁻¹^j)^2

theorem computable_sampleSize : Computable sampleSize :=
  Primrec.nat_pow.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id)

theorem computable_energyThreshold : Computable energyThreshold :=
  computable_rat_mul.comp
    (computable_rat_pow.comp (computable_rat_ofNat.comp computable_sampleSize) (Computable.const 2))
    (computable_rat_pow.comp
      (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) Computable.id) (Computable.const 2))

lemma EnergyCertificate.mono {h : ℤ} {A : List ℕ} {t : ℚ} {p q : ℚ × ℚ}
    (hp : EnergyCertificate h A t p) (hlo : p.1 ≤ q.1) (hhi : q.2 ≤ p.2) :
    EnergyCertificate h A t q := by
  have hlo' : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast hlo
  have hhi' : (q.2 : ℝ) ≤ p.2 := by exact_mod_cast hhi
  have hl := trigEnergy_lipschitz A h (p.1 : ℝ) q.1
  rw [abs_sub_comm (p.1 : ℝ) (q.1 : ℝ), abs_of_nonneg (sub_nonneg.mpr hlo')] at hl
  have he := (le_abs_self (trigEnergy A h p.1 - trigEnergy A h q.1)).trans hl
  have hn : (0 : ℝ) ≤ energyLipschitz A h := by positivity
  dsimp only [EnergyCertificate] at hp ⊢
  nlinarith

lemma exists_energyCertificate_unit {h : ℤ} {A : List ℕ} {t : ℚ} {x : ℝ}
    (hx : (t : ℝ) < trigEnergy A h x) (hx01 : x ∈ Ioo 0 1) :
    ∃ p : ℚ × ℚ, x ∈ Ioo (p.1 : ℝ) p.2 ∧ EnergyCertificate h A t p ∧
      0 ≤ p.1 ∧ p.2 ≤ 1 := by
  obtain ⟨p, hp, hc⟩ := exists_energyCertificate hx
  refine ⟨(max p.1 0, min p.2 1), ?_, hc.mono (le_max_left _ _) (min_le_left _ _),
    le_max_right _ _, min_le_right _ _⟩
  simp only [Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one, mem_Ioo]
  exact ⟨max_lt hp.1 hx01.1, lt_min hp.2 hx01.2⟩

def programBadEvent (e : Code) (h : ℤ) (j : ℕ) : Set (ℝ × (ℕ → Bool)) :=
  {p | p.1 ∈ Ioo 0 1 ∧ ∃ A : List ℕ,
    Encodable.encode A ∈ Code.eval ({z | p.2 z = true} : Set ℕ).oracle e j ∧
    A.length = sampleSize j ∧ A.Pairwise (· < ·) ∧
    (energyThreshold j : ℝ) < trigEnergy A h p.1}

private def programRectangle (e : Code) (h : ℤ) (p : ℕ × ProductRectangle) : Prop :=
  ∃ A : List ℕ,
    (OutputWitness e p.1 p.2.2.2 (Encodable.encode A) ∧
      EnergyCertificate h A (energyThreshold p.1) (p.2.1, p.2.2.1)) ∧
    (A.length = sampleSize p.1 ∧ A.Pairwise (· < ·)) ∧
    (0 ≤ p.2.1 ∧ p.2.2.1 ≤ 1)

private theorem re_programRectangle (e : Code) (h : ℤ) : REPred (programRectangle e h) := by
  let D := (ℕ × ProductRectangle) × List ℕ
  have hj : Computable (fun p : D ↦ p.1.1) := Computable.fst.comp Computable.fst
  have hlo : Computable (fun p : D ↦ p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hhi : Computable (fun p : D ↦ p.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hσ : Computable (fun p : D ↦ p.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hw := re_comp (re_OutputWitness e)
    (hj.pair (hσ.pair (Computable.encode.comp Computable.snd)))
  have he := re_comp (re_energyCertificate h)
    (Computable.snd.pair ((computable_energyThreshold.comp hj).pair (hlo.pair hhi)))
  have hlen : ComputablePred (fun p : D ↦ p.2.length = sampleSize p.1.1) :=
    ((Primrec.eq.decide.to_comp).comp (Primrec.list_length.to_comp.comp Computable.snd)
      (computable_sampleSize.comp hj)).computablePred
  have hsort := cp_comp computablePred_pairwise_lt (Computable.snd (α := ℕ × ProductRectangle))
  have hlo0 := cp_comp computablePred_rat_le ((Computable.const 0).pair hlo)
  have hhi1 := cp_comp computablePred_rat_le (hhi.pair (Computable.const 1))
  exact re_exists (re_and_cp (re_and hw he) (cp_and (cp_and hlen hsort) (cp_and hlo0 hhi1)))

theorem isUniformProductOpen_programBadEvent (e : Code) (h : ℤ) :
    IsUniformProductOpen (programBadEvent e h) := by
  refine ⟨programRectangle e h, re_programRectangle e h, ?_⟩
  intro j
  ext z
  simp only [programBadEvent, mem_ofPred_eq, mem_iUnion, programRectangle]
  constructor
  · rintro ⟨hz, A, hA, hlen, hsort, he⟩
    obtain ⟨σ, hσ, hw⟩ := (mem_eval_iff_outputWitness e z.2 j (Encodable.encode A)).mp hA
    obtain ⟨p, hp, hc, hp0, hp1⟩ := exists_energyCertificate_unit he hz
    exact ⟨(p.1,p.2,σ), ⟨A, ⟨hw,hc⟩, ⟨hlen,hsort⟩, hp0,hp1⟩, hp,hσ⟩
  · rintro ⟨p, ⟨A, ⟨hw,hc⟩, ⟨hlen,hsort⟩, hp0,hp1⟩, hp,hσ⟩
    have hp0' : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp0
    have hp1' : (p.2.1 : ℝ) ≤ 1 := by exact_mod_cast hp1
    exact ⟨⟨hp0'.trans_lt hp.1,hp.2.trans_le hp1'⟩, A, hw.sound hσ,
      hlen,hsort,hc.sound hp⟩

end BoundedHindman.Separation
