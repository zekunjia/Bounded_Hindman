import Bounded_Hindman.ReturnClassMatches
import Bounded_Hindman.RegionalTransitivity

namespace BoundedHindman.ReturnClass

open ExpArith ReindexAction CodedWord

variable {M : Type*} [ExpArith M] {S : Set (Set M)}
variable (h : ModelsACA0 M S)

local notation "W" => CodedWord M S 3
local notation "Tree" => WordTree M S 3 2
local notation "P" => CodedWord.pair h three_pos
local notation "prod" => productAction h
local notation "D" => ReindexAction.oneSidedShift (M := M) (S := S)

theorem pair_cofinal (A B : ReindexAction M S) (x y x' y' : W)
    (hc : ((prod A B).orbitFamily h (P x y)).CofinalLimit (P x' y')) (L b : M) :
    ∃ n : M, b < n ∧ WordAgree (A.act h n x) x' L ∧ WordAgree (B.act h n y) y' L := by
  obtain ⟨n,hn,hn'⟩ := hc (rowBound 0 L + rowBound 1 L) b
  refine ⟨n,hn,unpair_agree h ?_⟩
  change WordAgree ((prod A B).act h n (P x y)) _ _ at hn'
  rw [rowProduct_act] at hn'
  exact hn'

theorem pair_decomp {A B : ReindexAction M S} {x y z : W}
    (hc : ((prod A B).orbitFamily h (P x y)).CofinalLimit z) :
    ∃ u v : W, P u v = z := by
  refine ⟨z.row h 0,z.row h 1,pair_rows h three_pos z ?_⟩
  intro p hp₀ hp₁
  obtain ⟨n,_,hn⟩ := hc (p+1) 0
  exact (hn p (ExpArith.lt_add_one _)).symm.trans
    (rowProduct_padded h A B n (pair_padded h three_pos x y) p hp₀ hp₁)

theorem triple_cofinal (A : ReindexAction M S) (c w V Q w' V' : W)
    (hc : ((prod (prod D D) A).orbitFamily h (P (P c w) V)).CofinalLimit (P (P Q w') V'))
    (L b : M) : ∃ n : M, b < n ∧ WordAgree (oneSidedShift.act h n c) Q L ∧
        WordAgree (oneSidedShift.act h n w) w' L ∧ WordAgree (A.act h n V) V' L := by
  let l := rowBound (0 : M) L + rowBound 1 L
  obtain ⟨n,hn,h1,h2⟩ := pair_cofinal h _ _ _ _ _ _ hc (l+L) b
  rw [rowProduct_act] at h1
  obtain ⟨hu,hv⟩ := unpair_agree h (n := L) (h1.mono le_self_add)
  exact ⟨n,hn,hu,hv,h2.mono le_add_self⟩

theorem project (A : ReindexAction M S) (x y V : W)
    (hm : Minimal h (prod (prod D D) A) (P (P x y) V)) :
    Minimal h (prod D A) (P x V) := by
  obtain ⟨J,hJ,hi,hr⟩ := hm
  let π := CodedReindexMap.tripleFirstThird h.1.1.1
  have hcomm := CodedReindexMap.tripleFirstThird_semiconjugates h.1.1.1 D D A
  refine ⟨π.imageTree h J, ?_, π.image_forwardInvariant h three_width J hcomm hi,
    π.image_uniform_returns h J hcomm hr⟩
  rw [← CodedReindexMap.tripleFirstThird_act h three_pos x y V]
  exact π.image_hasPath_of_map h three_width J hJ

theorem matched_near {T : Tree} (hi : T.ForwardInvariant h D)
    (hd : T.DenseOrbits h D) {A : ReindexAction M S} {V w w₁ : W}
    (hw : T.HasPath w) (hw₁ : T.HasPath w₁) (d : ReturnTest h T) (k : M) :
    ∃ L : M, ∀ r t : M, L ≤ r → Match h A V w w₁ r t →
      d.near k w (oneSidedShift.act h t w₁) := by
  obtain ⟨l,hl⟩ := d.comp k
  obtain ⟨i,hi'⟩ := d.displacement hi hd l
  obtain ⟨j,hj⟩ := d.shift l
  obtain ⟨B,hB⟩ := d.close i
  obtain ⟨C,hC⟩ := d.close j
  refine ⟨B+C,?_⟩
  rintro r t hr ⟨_,n,b,hn,hb⟩
  refine hl _ _ _ hw (hi w hw (t+n)) (hi w₁ hw₁ t) ?_ ?_
  · apply hi' (oneSidedShift.act h b w) w (hi w hw b) hw
    apply hB _ _ (hi w hw b) (hi _ (hi w hw b) (t+n))
    rw [← oneSidedShift.act_add, add_comm (t+n) b]
    exact hb.symm.mono (le_self_add.trans hr)
  · rw [oneSidedShift.act_add]
    exact hj _ _ (hi w hw n) hw₁
      (hC _ _ (hi w hw n) hw₁ (hn.mono (le_add_self.trans hr))) t

theorem correct (T : Tree) (hi : T.ForwardInvariant h D) (hd : T.DenseOrbits h D)
    (A : ReindexAction M S) (J : Tree)
    (hJi : J.ForwardInvariant h (prod (prod D D) A))
    (w w₁ Q₁ V : W) (hw : T.HasPath w) (hw₁ : T.HasPath w₁)
    (hpath : J.HasPath (P (P Q₁ w₁) V))
    (hcopy : ∀ L : M, ∃ n : M,
      WordAgree (A.act h n V) V L ∧ WordAgree (oneSidedShift.act h n w) w₁ L) :
    ∃ Q w' : W, J.HasPath (P (P Q w') V) ∧ T.HasPath w' ∧ ReturnEq h T w w' := by
  obtain ⟨t,ht,ht'⟩ := (match_arith h A V w w₁).exists_coded_choice h
    (exists_match h A V w w₁ hcopy)
  let F := ((prod D D).orbitFamily h (P Q₁ w₁)).reindex h t ht
  obtain ⟨u,hu⟩ := F.exists_cofinal_limit h three_width
  have hpad : u.PairPadded := by
    intro p hp₀ hp₁
    obtain ⟨n,_,hn⟩ := hu (p+1) 0
    exact (hn p (ExpArith.lt_add_one _)).symm.trans
      (rowProduct_padded h D D (t n) (pair_padded h three_pos Q₁ w₁) p hp₀ hp₁)
  let Q := u.row h 0
  let w' := u.row h 1
  have hlim (L b : M) : ∃ r : M, b < r ∧ WordAgree (oneSidedShift.act h (t r) Q₁) Q L ∧
      WordAgree (oneSidedShift.act h (t r) w₁) w' L := by
    obtain ⟨r,hr,hrr⟩ := hu (rowBound 0 L + rowBound 1 L) b
    refine ⟨r,hr,unpair_agree h ?_⟩
    change WordAgree ((prod D D).act h (t r) (P Q₁ w₁)) u _ at hrr
    rw [rowProduct_act] at hrr
    change WordAgree _ (P (u.row h 0) (u.row h 1)) _
    rw [pair_rows h three_pos u hpad]
    exact hrr
  have hw' : T.HasPath w' := by
    apply ((oneSidedShift.orbitFamily h w₁).reindex h t ht).hasPath_of_cofinalLimit T
      (hF := fun i ↦ hi w₁ hw₁ (t i))
    intro L b
    obtain ⟨r,hr,_,hr'⟩ := hlim L b
    exact ⟨r,hr,hr'⟩
  refine ⟨Q,w',?_,hw',?_⟩
  · let G := ((prod (prod D D) A).orbitFamily h (P (P Q₁ w₁) V)).reindex h t ht
    apply G.hasPath_of_cofinalLimit J (hF := fun i ↦ hJi _ hpath (t i))
    intro L b
    obtain ⟨r,hr,hq,hw'₁⟩ := hlim L (L+b)
    refine ⟨r,lt_of_le_of_lt le_add_self hr,?_⟩
    change WordAgree ((prod (prod D D) A).act h (t r) (P (P Q₁ w₁) V)) _ _
    rw [rowProduct_act,rowProduct_act]
    exact pair_agree h three_pos (pair_agree h three_pos hq hw'₁)
      ((ht' r).1.mono (le_self_add.trans hr.le))
  · intro d k
    obtain ⟨l,hl⟩ := d.comp k
    obtain ⟨L,hL⟩ := matched_near h hi hd (A := A) (V := V) hw hw₁ d l
    obtain ⟨m,hm⟩ := d.close l
    obtain ⟨r,hr,_,hr'⟩ := hlim m L
    exact hl _ _ _ hw (hi _ hw₁ (t r)) hw'
      (hL r (t r) hr.le (ht' r)) (hm _ _ (hi _ hw₁ (t r)) hw' hr')

end BoundedHindman.ReturnClass
