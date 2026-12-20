import Bounded_Hindman.TransferBase
import Bounded_Hindman.CodedJoinings
import Bounded_Hindman.RelationCompactness

namespace BoundedHindman.EqualSums

open ExpArith ReindexAction CodedWord VisitCount

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "X" => WordTree M S 3 2
local notation "σ" => oneSidedShift
local notation "sh" => oneSidedShift.act h
local notation "P" => CodedWord.pair h three_pos

private noncomputable def pack (b : Fin 4 → W) : W :=
  P (P (b 0) (b 1)) (P (b 2) (b 3))

private noncomputable def extract (w : W) : Fin 4 → W :=
  ![(w.row h 0).row h 0, (w.row h 0).row h 1,
    (w.row h 1).row h 0, (w.row h 1).row h 1]

private noncomputable def action : ReindexAction M S :=
  rowProduct h.1.1.1 (rowProduct h.1.1.1 σ σ) (rowProduct h.1.1.1 σ σ)

private theorem extract_pack (b : Fin 4 → W) (j : Fin 4) :
    extract h (pack h b) j = b j := by
  fin_cases j <;> simp [extract, pack]

private theorem extract_act (w : W) (n : M) (j : Fin 4) :
    extract h ((action h).act h n w) j = sh n (extract h w j) := by
  fin_cases j <;> simp [extract, action, rowProduct_row_zero, rowProduct_row_one]

open WordTree (pairWindow agree_two_rows)

private theorem extract_agree {v w : W} {L : M} (ha : WordAgree v w (pairWindow (pairWindow L))) :
    ∀ j, WordAgree (extract h v j) (extract h w j) L := by
  obtain ⟨h0, h1⟩ := agree_two_rows h ha
  intro j
  fin_cases j
  · exact (agree_two_rows h h0).1
  · exact (agree_two_rows h h0).2
  · exact (agree_two_rows h h1).1
  · exact (agree_two_rows h h1).2

/-- A jointly recurrent tuple in the orbit closure.  Return sets are given as
arithmetically definable syndetic tests, so they can be counted internally. -/
theorem recurrent_tuple (b : Fin 4 → W) :
    ∃ b' : Fin 4 → W,
      (∀ L : M, ∃ d : M, ∀ j, WordAgree (sh d (b j)) (b' j) L) ∧
      ∀ L : M, ∃ G : M → Prop, ArithDefinable S (fun v : Fin 1 → M ↦ G (v 0)) ∧
        (∃ R : M, ∀ i, ∃ j ≤ R, G (i+j)) ∧
        ∀ n, G n → ∀ j, WordAgree (sh n (b' j)) (b' j) L := by
  let A := action h
  let F := A.orbitFamily h (pack h b)
  let Ω : X := F.cofinalTree h
  obtain ⟨T, ht, hsub, _, hret, _⟩ := A.exists_minimal_subsystem h three_width Ω
    (F.cofinalTree_unbounded h three_width)
    (A.orbit_cofinal_invariant h three_width (pack h b))
  obtain ⟨w, hw⟩ := T.hasPath_of_unbounded h ht
  have hlim := (F.cofinalTree_hasPath_iff h three_width w).mp (hsub w hw)
  refine ⟨extract h w, ?_, ?_⟩
  · intro L
    obtain ⟨d, _, hd⟩ := hlim (pairWindow (pairWindow L)) 0
    refine ⟨d, fun j ↦ ?_⟩
    have he := extract_agree h (L := L) hd j
    change WordAgree (extract h ((action h).act h d (pack h b)) j) _ _ at he
    rwa [extract_act, extract_pack] at he
  intro L
  let B := pairWindow (pairWindow L)
  obtain ⟨c, hc⟩ := exists_wordPrefix h.1 three_width w B
  have hu : NodeAgrees 2 (mPair B c) w := (nodeAgrees_pair_iff h.1.1.1 w).mpr hc.2
  obtain ⟨R, _, hR⟩ := hret _ (hc.isCodedSeq h.1.1.1) ⟨w, hw, hu⟩
  refine ⟨fun i ↦ NodeAgrees 2 (mPair B c) (A.act h i w), ?_, ⟨R, ?_⟩, ?_⟩
  · exact (A.orbitFamily h w).nodeAgrees_arith h.1.1.1 (.const _) (.var 0)
  · intro i
    obtain ⟨n, hi, hn, hh⟩ := hR w hw i
    obtain ⟨j, rfl⟩ := exists_add_of_le hi.le
    exact ⟨j, (le_of_add_le_add_left hn), hh⟩
  intro n hn j
  have ha : WordAgree (A.act h n w) w B := fun i hi ↦
    (((nodeAgrees_pair_iff h.1.1.1 (A.act h n w)).mp hn i hi).symm.trans (hc.2 i hi))
  have he := extract_agree h (L := L) ha j
  change WordAgree (extract h ((action h).act h n w) j) _ _ at he
  rwa [extract_act] at he

end BoundedHindman.EqualSums
