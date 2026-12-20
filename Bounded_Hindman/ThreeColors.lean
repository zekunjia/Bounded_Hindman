import Bounded_Hindman.ColorSets
import Bounded_Hindman.EvenReturns
import Bounded_Hindman.EqualSums
import Bounded_Hindman.ReturnClass
import Bounded_Hindman.RelationCompactness
import Bounded_Hindman.TernaryLow

/-!
# Three colors and sums of at most two distinct terms

The proof uses one-sided words and indexes each occurrence of a block by
its starting position. By combining the shift with its restriction to even
times, we compare one pair of words at time `t` and another at time `2 * t`.
-/

namespace BoundedHindman

open ExpArith ReindexAction CodedWord ReturnClass

/-- All singletons and sums of two distinct elements have the same color. -/
def ModelsHTTwoThree (M : Type*) [ExpArith M] (S : Set (Set M)) : Prop :=
  ∀ c : M → M, IsCodedFun M S c → (∀ x, c x < 3) →
    ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c H e

namespace ThreeColors

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

private theorem three_cases {a : M} (ha : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with he | hp
  · exact Or.inl he.symm
  · exact Or.inr (positive_lt_three_cases hp ha)

private theorem no_four (D : Set M) {a b y z : M}
    (ha : a < 3) (hb : b < 3) (hy : y < 3) (hz : z < 3)
    (hab : a ≠ b) (hyz : y ≠ z) (ha' : a ∈ D) (hb' : b ∈ D) (hy' : y ∉ D) (hz' : z ∉ D) :
    False := by
  have h₁ := three_cases ha
  have h₂ := three_cases hb
  have h₃ := three_cases hy
  have h₄ := three_cases hz
  grind

private theorem half_window (hI : ModelsISigma 0 M S) (N G t : M)
    (hlo : divM N 2 < t) (hhi : t ≤ divM N 2 + G) :
    ∃ x < 2*G+1, N + x = 2*t := by
  have hrep : 2 * divM N 2 + modM N 2 = N :=
    mul_divM_add_modM hI ExpArith.two_pos
  have hN : N ≤ 2*t := by
    calc
      N = 2 * divM N 2 + modM N 2 := hrep.symm
      _ ≤ 2 * divM N 2 + 2 := add_le_add le_rfl (modM_lt hI ExpArith.two_pos).le
      _ = 2 * (divM N 2 + 1) := by ring
      _ ≤ 2*t := mul_le_mul_of_nonneg_left (ExpArith.add_one_le_iff.mpr hlo) zero_le
  obtain ⟨x, hx⟩ := exists_add_of_le hN
  refine ⟨x, ExpArith.lt_add_one_iff.mpr ?_, hx.symm⟩
  apply le_of_add_le_add_left (a := N)
  rw [← hx]
  calc
    2*t ≤ 2*(divM N 2 + G) := mul_le_mul_of_nonneg_left hhi zero_le
    _ = 2 * divM N 2 + 2*G := mul_add _ _ _
    _ ≤ N + 2*G := add_le_add (le_self_add.trans_eq hrep) le_rfl

local notation "W" => CodedWord M S 3
local notation "Tree" => WordTree M S 3 2

private def tripleLen (l : M) : M := WordTree.pairWindow (l + WordTree.pairWindow l)

variable (h : ModelsACA0 M S)

local notation "P" => CodedWord.pair h three_pos
local notation "prod" => ReturnClass.productAction h
local notation "sh" => (oneSidedShift (M := M) (S := S))

/-- A return of the coded triple gives returns at the requested precision
in all three coordinates. -/
private theorem project_return (A : ReindexAction M S) (u v z : W) (t l : M)
    (he : WordAgree ((prod sh (prod sh A)).act h t (P v (P u z)))
      (P v (P u z)) (tripleLen l)) :
    WordAgree (oneSidedShift.act h t u) u l ∧ WordAgree (oneSidedShift.act h t v) v l ∧
      WordAgree (A.act h t z) z l := by
  simp only [productAction, rowProduct_act] at he
  obtain ⟨hv, hp⟩ := unpair_agree h (n := l + WordTree.pairWindow l) he
  obtain ⟨hu, hz⟩ := unpair_agree h (n := l) (hp.mono le_add_self)
  exact ⟨hu, hv.mono le_self_add, hz⟩

private theorem frequent (A : ReindexAction M S) (v : W) (hv : Minimal h A v)
    (l : M) :
    ∃ G : M, ∀ B : M, ∃ t : M, B < t ∧ t ≤ B + G ∧ WordAgree (A.act h t v) v l := by
  obtain ⟨T, hv, _, hret⟩ := hv
  obtain ⟨d, hd, _⟩ := hv l
  obtain ⟨G, _, hr⟩ := hret (mPair l d) (hd.isCodedSeq h.1.1.1)
    ⟨v, hv, (nodeAgrees_pair_iff h.1.1.1 v).mpr hd.2⟩
  refine ⟨G, ?_⟩
  intro B
  obtain ⟨t, ht, hG, hhit⟩ := hr v hv B
  have he := (nodeAgrees_pair_iff h.1.1.1 (A.act h t v)).mp hhit
  exact ⟨t, ht, hG, fun i hi ↦ (he i hi).symm.trans (hd.2 i hi)⟩

private theorem simultaneous (Y₁ Y₂ Z₁ Z₂ z : W)
    (hY : Y₁ 0 ≠ Y₂ 0) (hZ : Z₁ 0 ≠ Z₂ 0)
    (hmin : Minimal h (prod sh (prod sh (twice (prod sh (prod sh sh)))))
      (P Z₂ (P Z₁ (P Y₂ (P Y₁ z))))) :
    ∃ G : M, ∀ B : M, ∃ t : M, B < t ∧ t ≤ B + G ∧
      Y₁ (2*t) ≠ Y₂ (2*t) ∧ Z₁ t ≠ Z₂ t := by
  let A := prod sh (prod sh sh)
  let v := P Y₂ (P Y₁ z)
  obtain ⟨G, hr⟩ := frequent h _ _ hmin (tripleLen (tripleLen 1))
  refine ⟨G, ?_⟩
  intro B
  obtain ⟨t, ht, hG, hr'⟩ := hr B
  obtain ⟨hZ₁, hZ₂, hv⟩ := project_return h (twice A) Z₁ Z₂ v t (tripleLen 1) hr'
  rw [twice_act] at hv
  obtain ⟨hY₁, hY₂, _⟩ := project_return h sh Y₁ Y₂ z (2*t) 1 hv
  have origin {w : W} {s : M} (hw : WordAgree (oneSidedShift.act h s w) w 1) :
      w s = w 0 := by
    have he : w (s+0) = w 0 := hw 0 zero_lt_one
    rwa [add_zero] at he
  have hl : (1 : M) ≤ tripleLen 1 := by
    have hpos : 0 < tripleLen (1 : M) :=
      (zero_le.trans_lt (ExpArith.lt_add_one _)).trans_le le_self_add
    simpa only [zero_add] using ExpArith.add_one_le_iff.mpr hpos
  exact ⟨t, ht, hG, by rwa [origin hY₁, origin hY₂],
    by rwa [origin (hZ₁.mono hl), origin (hZ₂.mono hl)]⟩

/-- Keep the actual copy time tied to the return of the reference. -/
private theorem first_value (c Y Q : W) (u i k N A C n x r : M)
    (hs : i+k=N) (hi : NodeAgrees 2 u (oneSidedShift.act h i Y))
    (hk : NodeAgrees 2 u (oneSidedShift.act h k Q))
    (hC : C < n)
    (hQ : WordAgree (oneSidedShift.act h n c) Q (N+A+r+mUnpair1 u))
    (hY : WordAgree (oneSidedShift.act h n Y) Y (N+A+r+mUnpair1 u))
    (hx : x < r) (D : M → Set M)
    (hread : ∀ p : M, NodeAgrees 2 u (oneSidedShift.act h i Y) →
      C < p → NodeAgrees 2 u (oneSidedShift.act h p c) →
      oneSidedShift.act h i Y (p+A+x) ∈ D x) :
    Y (N+A+x) ∈ D x := by
  have hkn : k ≤ N+A+r := by
    rw [← hs]
    exact (le_add_self.trans le_self_add).trans le_self_add
  have hcopy : NodeAgrees 2 u (oneSidedShift.act h (n+k) c) := by
    intro y hy
    have hy' : k+y < N+A+r+mUnpair1 u := add_lt_add_of_le_of_lt hkn hy
    change seqAt 2 (mUnpair2 u) y = c (n+k+y)
    rw [add_assoc n k y]
    exact (hk y hy).trans (hQ (k+y) hy').symm
  have hm := hread (n+k) hi (hC.trans_le le_self_add) hcopy
  change Y (i+(n+k+A+x)) ∈ D x at hm
  have hx' : N+A+x < N+A+r+mUnpair1 u :=
    (add_lt_add_right hx (N+A)).trans_le le_self_add
  have he : Y (n+(N+A+x)) = Y (N+A+x) := hY _ hx'
  rw [show i+(n+k+A+x) = n+(N+A+x) by rw [← hs]; ac_rfl, he] at hm
  exact hm

/-- Opposite membership for two distinct pairs of letters, read at a
common column chosen using the equal-sums lemma. -/
private theorem compare (c : W) (T : Tree) (hT : T.UnboundedLengths)
    (hinv : T.ForwardInvariant h sh)
    (hret : T.UniformCylinderReturns h sh)
    (hno : ¬ ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e)
    (z Y₁ Y₂ Z₁ Z₂ Q : W)
    (hz : T.HasPath z) (hy₁ : T.HasPath Y₁) (hy₂ : T.HasPath Y₂)
    (hz₁ : T.HasPath Z₁) (hz₂ : T.HasPath Z₂) (hq : T.HasPath Q)
    (ey₁ : ReturnEq h T z Y₁) (ey₂ : ReturnEq h T z Y₂)
    (ez₁ : ReturnEq h T z Z₁) (ez₂ : ReturnEq h T z Z₂) (eq : ReturnEq h T z Q)
    (hmatch : ∀ l B : M, ∃ n : M, B < n ∧ WordAgree (oneSidedShift.act h n c) Q l ∧
      WordAgree (oneSidedShift.act h n Y₁) Y₁ l ∧ WordAgree (oneSidedShift.act h n Y₂) Y₂ l)
    (hboth : ∃ G : M, ∀ B : M, ∃ t : M, B < t ∧ t ≤ B + G ∧
      Y₁ (2*t) ≠ Y₂ (2*t) ∧ Z₁ t ≠ Z₂ t) : False := by
  obtain ⟨G, hG⟩ := hboth
  let r := 2*G+1
  obtain ⟨u, A, C, D, hu, _, hin, hout⟩ := ColorSets.minimal h c T hT hinv hno r
  let a : Fin 4 → W := ![Y₁, Y₂, Z₁, Z₂]
  let b : Fin 4 → W := ![Q, Q, Z₁, Z₂]
  have ha (j : Fin 4) : T.HasPath (a j) := by
    fin_cases j
    · exact hy₁
    · exact hy₂
    · exact hz₁
    · exact hz₂
  have hb (j : Fin 4) : T.HasPath (b j) := by
    fin_cases j
    · exact hq
    · exact hq
    · exact hz₁
    · exact hz₂
  have her (v : Fin 4 → W) (hv : ∀ j, T.HasPath (v j))
      (he : ∀ j, ReturnEq h T z (v j)) (j : Fin 4) : ReturnEq h T (v 0) (v j) :=
    ReturnEq.trans h (hv 0) hz (hv j) (ReturnEq.symm h hz (hv 0) (he 0)) (he j)
  have ea : ∀ j, ReturnEq h T (a 0) (a j) := by
    apply her a ha
    intro j
    fin_cases j
    · exact ey₁
    · exact ey₂
    · exact ez₁
    · exact ez₂
  have eb : ∀ j, ReturnEq h T (b 0) (b j) := by
    apply her b hb
    intro j
    fin_cases j
    · exact eq
    · exact eq
    · exact ez₁
    · exact ez₂
  obtain ⟨N, hN⟩ := equalSums h T hinv hret u hu a b ha hb ea eb
  obtain ⟨n, hn, hnc, hny₁, hny₂⟩ := hmatch (N+A+r+mUnpair1 u) C
  obtain ⟨t, ht, ht', dy, dz⟩ := hG (divM (N+A) 2)
  obtain ⟨x, hx, he⟩ := half_window h.1.1.1 (N+A) G t ht ht'
  apply no_four (D x) (Y₁.bound _) (Y₂.bound _) (Z₁.bound _) (Z₂.bound _) dy dz
  · obtain ⟨i,k,hs,hi,hk⟩ := hN 0
    rw [← he]
    exact first_value h c Y₁ Q u i k N A C n x r hs hi hk hn hnc hny₁ hx D
      (fun p hu' hp hp' ↦ hin _ p (hinv _ hy₁ i) hu' hp hp' x hx)
  · obtain ⟨i,k,hs,hi,hk⟩ := hN 1
    rw [← he]
    exact first_value h c Y₂ Q u i k N A C n x r hs hi hk hn hnc hny₂ hx D
      (fun p hu' hp hp' ↦ hin _ p (hinv _ hy₂ i) hu' hp hp' x hx)
  · obtain ⟨i,k,hs,hi,hk⟩ := hN 2
    exact hout Z₁ i k hz₁ hi hk x hx t (by rw [hs, he])
  · obtain ⟨i,k,hs,hi,hk⟩ := hN 3
    exact hout Z₂ i k hz₂ hi hk x hx t (by rw [hs, he])

include h in
/-- Every model of ACA₀ satisfies the three-color bounded Hindman principle,
with no apartness requirement and no repeated summands. -/
theorem _root_.BoundedHindman.modelsHTTwoThree_of_modelsACA0 : ModelsHTTwoThree M S := by
  intro f hf hb
  let c : W := ⟨f, hf, hb⟩
  change ∃ H ∈ S, Unbounded H ∧ ∃ e : M, Homogeneous c.val H e
  by_contra hno
  let family := oneSidedShift.orbitFamily h c
  let Ω : Tree := family.cofinalTree h
  obtain ⟨T, hT, hsub, hinv, hret, hdense⟩ := oneSidedShift.exists_minimal_subsystem h
    three_width Ω (family.cofinalTree_unbounded h three_width)
    (oneSidedShift.orbit_cofinal_invariant h three_width c)
  have hsource (w : W) (hw : T.HasPath w) : family.CofinalLimit w :=
    (family.cofinalTree_hasPath_iff h three_width w).mp (hsub w hw)
  obtain ⟨z, hz, hcommon⟩ := ReturnClass.common h T hT hinv hdense c hsource hno
  -- The initial reference is immaterial, so keep z itself as a passive row.
  obtain ⟨Y₁, Y₂, hy₁, hy₂, ey₁, ey₂, hY, hm⟩ :=
    (hcommon sh z ⟨T, hz, hinv, hret⟩).2
  let A := prod sh (prod sh sh)
  let Y := P Y₂ (P Y₁ z)
  obtain ⟨Q, hq, eq, hreturn⟩ := (hcommon A Y hm).1
  obtain ⟨Z₁, Z₂, hz₁, hz₂, ez₁, ez₂, hZ, hm'⟩ :=
    (hcommon (twice A) Y (Minimal.twice h hm)).2
  refine compare h c T hT hinv hret hno z Y₁ Y₂ Z₁ Z₂ Q hz hy₁ hy₂ hz₁
    hz₂ hq ey₁ ey₂ ez₁ ez₂ eq ?_ (simultaneous h Y₁ Y₂ Z₁ Z₂ z hY hZ hm')
  intro l B
  obtain ⟨n, hn, hc, hY'⟩ := hreturn (l + tripleLen l) B
  obtain ⟨h₁, h₂, _⟩ := project_return h sh Y₁ Y₂ z n l (hY'.mono le_add_self)
  exact ⟨n, hn, hc.mono le_self_add, h₁, h₂⟩

end ThreeColors

end BoundedHindman
