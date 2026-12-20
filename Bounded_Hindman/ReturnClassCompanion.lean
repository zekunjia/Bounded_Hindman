import Bounded_Hindman.ReturnClassLift
import Bounded_Hindman.ColorSets

namespace BoundedHindman.ReturnClass

open ExpArith ReindexAction CodedWord

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "Tree" => WordTree M S 3 2
local notation "P" => CodedWord.pair h three_pos
local notation "prod" => productAction h
local notation "D" => ReindexAction.oneSidedShift (M := M) (S := S)

theorem transfer {T : Tree} (hi : T.ForwardInvariant h D)
    (hd : T.DenseOrbits h D) {w w' z z' : W}
    (hw : T.HasPath w) (hw' : T.HasPath w') (hz : T.HasPath z) (hz' : T.HasPath z')
    (he : ReturnEq h T w w')
    (hc : ∀ L : M, ∃ n : M,
      WordAgree (oneSidedShift.act h n w) w' L ∧ WordAgree (oneSidedShift.act h n z) z' L) :
    ReturnEq h T z z' := by
  intro d k
  obtain ⟨i,hi'⟩ := d.comp k
  obtain ⟨j,hj⟩ := d.displacement hi hd i
  obtain ⟨l,hl⟩ := d.comp j
  obtain ⟨a,ha⟩ := d.close i
  obtain ⟨b,hb⟩ := d.close l
  obtain ⟨n,hn,hn'⟩ := hc (a+b)
  exact hi' _ _ _ hz (hi z hz n) hz'
    (hj w z hw hz n (hl _ _ _ hw hw' (hi w hw n) (he d l)
      (hb _ _ hw' (hi w hw n) (hn.symm.mono le_add_self))))
    (ha _ _ (hi z hz n) hz' (hn'.mono le_self_add))

/-- A return of V and a simultaneous source copy at unbounded times. -/
def Copies (A : ReindexAction M S) (c V Q : W) : Prop :=
  ∀ L b : M, ∃ n : M, b < n ∧
    WordAgree (oneSidedShift.act h n c) Q L ∧ WordAgree (A.act h n V) V L

theorem companion {T : Tree} (hi : T.ForwardInvariant h D)
    (hd : T.DenseOrbits h D) {w w' c Q : W}
    (hw : T.HasPath w) (hw' : T.HasPath w') (hQ : T.HasPath Q)
    (he : ReturnEq h T w w')
    (A : ReindexAction M S) (V : W) (hm : Minimal h (prod D A) (P Q V))
    (hc : ∀ L b : M, ∃ n : M, b < n ∧
      WordAgree (oneSidedShift.act h n c) Q L ∧ WordAgree (oneSidedShift.act h n w) w' L ∧
      WordAgree (A.act h n V) V L)
    (hno : ¬ ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e) :
    ∃ Q' : W, T.HasPath Q' ∧ ReturnEq h T Q Q' ∧ Q 0 ≠ Q' 0 ∧
      Minimal h (prod D A) (P Q' V) := by
  let R (L n : M) := L < n ∧ WordAgree (oneSidedShift.act h n c) Q L ∧
    WordAgree (oneSidedShift.act h n w) w' L ∧ WordAgree (A.act h n V) V L
  have hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)) :=
    ((ArithFunction.var 0).lt (.var 1)).and
      (((oneSidedShift.orbitFamily h c).agrees_arith h.1.1.1 Q (.var 1) (.var 0)).and
      (((oneSidedShift.orbitFamily h w).agrees_arith h.1.1.1 w' (.var 1) (.var 0)).and
       ((A.orbitFamily h V).agrees_arith h.1.1.1 V (.var 1) (.var 0))))
  obtain ⟨n,hn,hn'⟩ := hR.exists_coded_choice h (fun L ↦ hc L L)
  let F := (oneSidedShift.orbitFamily h Q).reindex h n hn
  obtain ⟨Q',hQ'⟩ := F.exists_cofinal_limit h three_width
  have hp := F.hasPath_of_cofinalLimit T hQ' (fun j ↦ hi Q hQ (n j))
  refine ⟨Q',hp,transfer h hi hd hw hw' hQ hp he ?_,?_,?_⟩
  · intro L
    obtain ⟨j,hj,hj'⟩ := hQ' L L
    exact ⟨n j, (hn' j).2.2.1.mono hj.le,hj'⟩
  · intro heq
    apply hno
    apply marked h c Q
    intro L b
    obtain ⟨j,hj,hj'⟩ := hQ' 1 (L+b)
    refine ⟨n j,(lt_of_le_of_lt le_add_self hj).trans (hn' j).1,
      (hn' j).2.1.mono (le_self_add.trans hj.le),?_⟩
    have eq : Q (n j + 0) = Q' 0 := hj' 0 zero_lt_one
    rw [add_zero] at eq
    exact eq.trans heq.symm
  · obtain ⟨K,hpK,hKi,hKr⟩ := hm
    refine ⟨K,?_,hKi,hKr⟩
    let G := ((prod D A).orbitFamily h (P Q V)).reindex h n hn
    apply G.hasPath_of_cofinalLimit K (hF := fun j ↦ hKi _ hpK (n j))
    intro L b
    obtain ⟨j,hj,hj'⟩ := hQ' L (L+b)
    refine ⟨j,lt_of_le_of_lt le_add_self hj,?_⟩
    change WordAgree ((prod D A).act h (n j) (P Q V)) _ L
    rw [rowProduct_act]
    exact pair_agree h three_pos hj' ((hn' j).2.2.2.mono (le_self_add.trans hj.le))

/-- Adjoin an arbitrary minimal reference to the fixed joining of (c,w).
A second output is available in the same class with another root letter. -/
theorem options {T : Tree} (hi : T.ForwardInvariant h D)
    (hd : T.DenseOrbits h D) {w z c : W} (hw : T.HasPath w) (hz : T.HasPath z)
    (K : Tree) (hp : K.HasPath (P z w))
    (hKi : K.ForwardInvariant h (prod D D)) (hKr : K.UniformCylinderReturns h (prod D D))
    (hsub : ∀ a, K.HasPath a → T.HasPath (a.row h 0))
    (hcof : ∀ a, K.HasPath a → ((prod D D).orbitFamily h (P c w)).CofinalLimit a)
    (hno : ¬ ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e)
    (A : ReindexAction M S) (V : W) (hV : Minimal h A V) :
    ∃ Q Q' : W, T.HasPath Q ∧ T.HasPath Q' ∧ ReturnEq h T z Q ∧ ReturnEq h T z Q' ∧
      Copies h A c V Q ∧ Q 0 ≠ Q' 0 ∧
      Minimal h (prod D A) (P Q V) ∧ Minimal h (prod D A) (P Q' V) := by
  obtain ⟨J,a,hJ,hJi,hJr,hJsub,hJcof⟩ :=
    join h (prod D D) A K hKi _ hp (P c w) (hcof _ hp) V hV
  have hK : K.HasPath a := by simpa only [row_pair_zero] using hJsub _ hJ
  obtain ⟨Q₁,w₁,rfl⟩ := pair_decomp h (hcof a hK)
  have hw₁ : T.HasPath w₁ := by
    apply (oneSidedShift.orbitFamily h w).hasPath_of_cofinalLimit T
      (hF := fun n ↦ hi w hw n)
    intro L b
    obtain ⟨n,hn,_,hn'⟩ := pair_cofinal h _ _ _ _ _ _ (hcof _ hK) L b
    exact ⟨n,hn,hn'⟩
  have hcopy (L : M) : ∃ n : M, WordAgree (A.act h n V) V L ∧
      WordAgree (oneSidedShift.act h n w) w₁ L := by
    obtain ⟨n,_,_,hn,hv⟩ := triple_cofinal h _ _ _ _ _ _ _ (hJcof _ hJ) L 0
    exact ⟨n,hv,hn⟩
  obtain ⟨Q,w',hJ',hw',he⟩ := correct h T hi hd A J hJi w w₁ Q₁ V hw hw₁ hJ hcopy
  have hK' : K.HasPath (P Q w') := by simpa only [row_pair_zero] using hJsub _ hJ'
  have hQ : T.HasPath Q := by simpa only [row_pair_zero] using hsub _ hK'
  have heQ : ReturnEq h T z Q := by
    apply transfer h hi hd hw hw' hz hQ he
    intro L
    obtain ⟨n,hn⟩ := hKr.denseOrbits h three_width K _ _ hp _ hK'
      (rowBound 0 L + rowBound 1 L)
    rw [rowProduct_act] at hn
    obtain ⟨hq,hw''⟩ := unpair_agree h hn
    exact ⟨n,hw'',hq⟩
  have hc := triple_cofinal h _ _ _ _ _ _ _ (hJcof _ hJ')
  have hm := project h A Q w' V ⟨J,hJ',hJi,hJr⟩
  obtain ⟨Q',hQ',he',hne,hm'⟩ := companion h hi hd hw hw' hQ he A V hm hc hno
  refine ⟨Q,Q',hQ,hQ',heQ,ReturnEq.trans h hz hQ hQ' heQ he',?_,hne,hm,hm'⟩
  intro L b
  obtain ⟨n,hn,hs,_,hv⟩ := hc L b
  exact ⟨n,hn,hs,hv⟩

end BoundedHindman.ReturnClass
