import Bounded_Hindman.ReturnClassCompanion
import Bounded_Hindman.CompactReturns

namespace BoundedHindman.ReturnClass

open ExpArith ReindexAction CodedWord

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "Tree" => WordTree M S 3 2
local notation "P" => CodedWord.pair h three_pos
local notation "prod" => productAction h
local notation "D" => ReindexAction.oneSidedShift (M := M) (S := S)

/-- A single `ReturnEq` class works for every minimal reference word `V`.
For each such `V`, there is a word `Q` in the class such that for every
length `l`, at arbitrarily late times the shift of `c` agrees with `Q` and
the action on `V` agrees with `V`, both on the first `l` letters.
The class also contains two words with different first letters that form
a minimal triple with `V`. -/
theorem common (T : Tree) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant h D) (hdense : T.DenseOrbits h D) (c : W)
    (hsources : ∀ z, T.HasPath z → (oneSidedShift.orbitFamily h c).CofinalLimit z)
    (hno : ¬ ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e) :
    ∃ z : W, T.HasPath z ∧ ∀ (A : ReindexAction M S) (V : W), Minimal h A V →
      (∃ Q : W, T.HasPath Q ∧ ReturnEq h T z Q ∧ ∀ l b : M, ∃ n : M, b < n ∧
        WordAgree (oneSidedShift.act h n c) Q l ∧ WordAgree (A.act h n V) V l) ∧
      ∃ Y₁ Y₂ : W, T.HasPath Y₁ ∧ T.HasPath Y₂ ∧
        ReturnEq h T z Y₁ ∧ ReturnEq h T z Y₂ ∧ Y₁ 0 ≠ Y₂ 0 ∧
        Minimal h (prod D (prod D A)) (P Y₂ (P Y₁ V)) := by
  obtain ⟨w,hw⟩ := T.hasPath_of_unbounded h hT
  have hm : Minimal h D w :=
    ⟨T,hw,hinv,oneSidedShift.uniform_returns_of_dense h T hinv hdense⟩
  obtain ⟨K,z,hK,hKi,hKr,hsub,hcof⟩ :=
    join h D D T hinv w hw c (hsources w hw) w hm
  have hz : T.HasPath z := by simpa only [row_pair_zero] using hsub _ hK
  have opt := options h hinv hdense hw hz K hK hKi hKr hsub hcof hno
  refine ⟨z,hz,?_⟩
  intro A V hV
  obtain ⟨Y₁,_,hY₁,_,he₁,_,hc,_,hm₁,_⟩ := opt A V hV
  refine ⟨⟨Y₁,hY₁,he₁,hc⟩,?_⟩
  obtain ⟨u,v,hu,hv,heu,hev,_,hne,hmu,hmv⟩ := opt _ _ hm₁
  by_cases h₀ : Y₁ 0 = u 0
  · exact ⟨Y₁,v,hY₁,hv,he₁,hev,fun eq ↦ hne (h₀.symm.trans eq),hmv⟩
  · exact ⟨Y₁,u,hY₁,hu,he₁,heu,h₀,hmu⟩

end BoundedHindman.ReturnClass
