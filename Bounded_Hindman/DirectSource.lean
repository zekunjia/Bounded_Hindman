import Bounded_Hindman.DynamicalCompactness
import Bounded_Hindman.CodedProducts
import Bounded_Hindman.OccurrenceReflectionLocal

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

def ForwardCover (E : Set M) (R : M) : Prop :=
  ∀ N : M, 0 < N → ∀ B : M, ∃ a : M, B < a ∧
    ∀ i : M, 0 < i → i ≤ N → ∃ h : M, 0 < h ∧ h ≤ R ∧ a + i + h ∈ E

theorem ForwardCover.mono {E F : Set M} {R : M}
    (h : ForwardCover E R) (hEF : E ⊆ F) : ForwardCover F R := by
  intro N hN B
  obtain ⟨a, ha, hcover⟩ := h N hN B
  refine ⟨a, ha, fun i hi hiN ↦ ?_⟩
  obtain ⟨t, ht, htR, hmem⟩ := hcover i hi hiN
  exact ⟨t, ht, htR, hEF hmem⟩

namespace Direct

theorem finite_arith_function_bound (hACA : ModelsACA0 M S) (f : M → M)
    (hf : ArithFunction S (fun v : Fin 1 → M ↦ f (v 0))) (C : M) :
    ∃ D : M, ∀ x < C, f x < D := by
  have hgraph : ArithDefinable S (fun v : Fin 2 → M ↦ f (v 0) = v 1) := hf
  obtain ⟨D, hD⟩ := hgraph.collection hACA C (fun x _ ↦ ⟨f x, rfl⟩)
  exact ⟨D, fun x hx ↦ by obtain ⟨y, hy, hxy⟩ := hD x hx; simpa only [hxy] using hy⟩

theorem exists_prefix_bounds (hACA : ModelsACA0 M S)
    (R : M → M) (hR : IsCodedFun M S R) (K : M) :
    ∃ ρ : M → M, IsCodedFun M S ρ ∧ ∀ n : M, 0 < ρ n ∧
      ∀ c < exp2 (K * n), R (mPair n c) ≤ ρ n := by
  have hRf := ArithFunction.of_isCodedFun hACA.1.1.1 hR
  have hpair : ArithFunction S (fun v : Fin 3 → M ↦ mPair (v 0) (v 2)) :=
    ArithFunction.mPair hACA.1.1.1 (.var 0) (.var 2)
  have hval := hRf.comp (fun _ ↦ fun v : Fin 3 → M ↦ mPair (v 0) (v 2)) (fun _ ↦ hpair)
  have hbound : ArithFunction S (fun v : Fin 3 → M ↦ exp2 (K * v 0)) :=
    ((ArithFunction.const K).mul (.var 0)).exp2
  have hdef : ArithDefinable S (fun v : Fin 2 → M ↦
      0 < v 1 ∧ ∀ c < exp2 (K * v 0), R (mPair (v 0) c) ≤ v 1) := by
    exact (((ArithFunction.const 0).lt (ArithFunction.var (1 : Fin 2))).and
      (((ArithFunction.var 2).lt hbound).imp (hval.le (.var 1))).all).congr (fun _ ↦ Iff.rfl)
  apply ArithDefinable.exists_coded_choice
    (R := fun n D ↦ 0 < D ∧ ∀ c < exp2 (K * n), R (mPair n c) ≤ D) hdef hACA
  intro n
  have hpairn : ArithFunction S (fun v : Fin 1 → M ↦ mPair n (v 0)) :=
    ArithFunction.mPair hACA.1.1.1 (.const n) (.var 0)
  have hfn : ArithFunction S (fun v : Fin 1 → M ↦ R (mPair n (v 0))) :=
    (hRf.comp (fun _ ↦ fun v : Fin 1 → M ↦ mPair n (v 0)) (fun _ ↦ hpairn)).congr
      (fun _ ↦ rfl)
  obtain ⟨D, hD⟩ := finite_arith_function_bound hACA (fun x ↦ R (mPair n x)) hfn (exp2 (K * n))
  exact ⟨D + 1, lt_of_le_of_lt zero_le (ExpArith.lt_add_one D),
    fun c hc ↦ (hD c hc).le.trans le_self_add⟩

end Direct

namespace ReindexAction

theorem minimalTree_coded_uniform_returns (A : ReindexAction M S)
    (hACA : ModelsACA0 M S) {r K : M} (T : WordTree M S r K)
    (hT : T.UnboundedLengths) (hinv : T.ForwardInvariant hACA A) :
    ∃ ρ : M → M, IsCodedFun M S ρ ∧ ∀ n : M, 0 < ρ n ∧
      ∀ z z' : CodedWord M S r,
        (A.minimalTree hACA T hT).HasPath z → (A.minimalTree hACA T hT).HasPath z' →
        ∀ B : M, ∃ m : M, B < m ∧ m ≤ B + ρ n ∧ WordAgree (A.act hACA m z) z' n := by
  obtain ⟨R, hR, hret⟩ := A.minimalTree_coded_return_bounds hACA T hT hinv
  obtain ⟨ρ, hρ, hρbound⟩ := Direct.exists_prefix_bounds hACA R hR K
  refine ⟨ρ, hρ, fun n ↦ ⟨(hρbound n).1, fun z z' hz hz' B ↦ ?_⟩⟩
  obtain ⟨c, hc, _⟩ := hz' n
  have hp : NodeAgrees K (mPair n c) z' :=
    (nodeAgrees_pair_iff hACA.1.1.1 z').mpr hc.2
  obtain ⟨m, hBm, hm, hhit⟩ := (hret (mPair n c)).2 ⟨z', hz', hp⟩ z hz B
  have hhit' := (nodeAgrees_pair_iff hACA.1.1.1 (A.act hACA m z)).mp hhit
  exact ⟨m, hBm, hm.trans (add_le_add le_rfl ((hρbound n).2 c hc.1)),
    fun i hi ↦ (hhit' i hi).symm.trans (hc.2 i hi)⟩

def sourceSet (A : ReindexAction M S) (hACA : ModelsACA0 M S) {r : M}
    (w target : CodedWord M S r) (n cutoff : M) : Set M :=
  {b | cutoff < b ∧ WordAgree (A.act hACA b w) target n}

theorem sourceSet_mem (A : ReindexAction M S) (hACA : ModelsACA0 M S) {r : M}
    (w target : CodedWord M S r) (n cutoff : M) : A.sourceSet hACA w target n cutoff ∈ S := by
  have hw := ArithFunction.of_isCodedFun hACA.1.1.1 w.coded
  have ht := ArithFunction.of_isCodedFun hACA.1.1.1 target.coded
  have hleft := hw.comp (fun _ ↦ fun v : Fin 2 → M ↦ A.idx (v 0) (v 1))
    (fun _ ↦ A.idx_arith)
  have hright := ht.reindex (fun _ ↦ (1 : Fin 2))
  have hdef : ArithDefinable S (fun v : Fin 1 → M ↦
      cutoff < v 0 ∧ WordAgree (A.act hACA (v 0) w) target n) := by
    exact (((ArithFunction.const cutoff).lt (ArithFunction.var (0 : Fin 1))).and
      (((ArithFunction.var (1 : Fin 2)).lt (.const n)).imp (hleft.eq hright)).all).congr
      (fun _ ↦ Iff.rfl)
  exact hdef.comprehension hACA

theorem sourceSet_forwardCover (A : ReindexAction M S) (hACA : ModelsACA0 M S)
    {r K : M} (w target : CodedWord M S r) (T : WordTree M S r K)
    (hT : T.UnboundedLengths)
    (hsource : ∀ z : CodedWord M S r, T.HasPath z → (A.orbitFamily hACA w).CofinalLimit z)
    (n R : M) (hret : ∀ z : CodedWord M S r, T.HasPath z →
      ∀ B : M, ∃ m : M, B < m ∧ m ≤ B + R ∧ WordAgree (A.act hACA m z) target n)
    (cutoff : M) : ForwardCover (A.sourceSet hACA w target n cutoff) R := by
  intro N _ B
  obtain ⟨z, hz⟩ := T.hasPath_of_unbounded hACA hT
  have hbfun : ArithFunction S (fun v : Fin 1 → M ↦ A.bound (v 0) n) :=
    A.bound_comp_arith (ArithFunction.var 0) (ArithFunction.const n)
  obtain ⟨Q, hQ⟩ := Direct.finite_arith_function_bound hACA (fun t ↦ A.bound t n)
    hbfun (N + R + 1)
  obtain ⟨a, ha, hagree⟩ := hsource z hz Q (max B cutoff)
  refine ⟨a, (le_max_left B cutoff).trans_lt ha, fun i _ hiN ↦ ?_⟩
  obtain ⟨m, him, hm, hhit⟩ := hret z hz i
  obtain ⟨h, heq⟩ := exists_add_of_le him.le
  have hh : 0 < h := by
    have heq' := heq
    rw [heq'] at him
    exact lt_of_add_lt_add_left (by simpa only [add_zero] using him)
  have hhR : h ≤ R := by
    rw [heq] at hm
    exact le_of_add_le_add_left hm
  have hmN : m < N + R + 1 :=
    ExpArith.lt_add_one_iff.mpr (hm.trans (add_le_add hiN le_rfl))
  have hshift : WordAgree (A.act hACA m (A.act hACA a w)) (A.act hACA m z) n :=
    A.act_agree hACA m n (hagree.mono (hQ m hmN).le)
  refine ⟨h, hh, hhR, ?_, ?_⟩
  · have hca : cutoff < a := (le_max_right B cutoff).trans_lt ha
    exact hca.trans_le (le_self_add.trans le_self_add)
  · have hsum : a + i + h = m + a := by rw [heq]; ac_rfl
    rw [hsum, A.act_add]
    exact hshift.trans hhit

end ReindexAction

namespace Direct

theorem binary_width : (2 : M) ≤ exp2 1 := by rw [exp2_one]

theorem even_mem (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    bitSet (fun x ↦ c (2 * x)) ∈ S :=
  (((ArithFunction.const (2 : M)).mul (ArithFunction.var (0 : Fin 1))).mem hc).comprehension hACA

theorem not_mem (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    bitSet (fun x ↦ !(c x)) ∈ S := by
  have h := ((ArithDefinable.mem hc (0 : Fin 1)).not).comprehension hACA
  convert h using 1
  ext x
  cases hx : c x <;> simp [bitSet, hx]

noncomputable def sourceWord (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : CodedWord M S (2 : M) :=
  CodedWord.pair hACA ExpArith.two_pos
    (CodedWord.ofBool hACA (fun x ↦ c (2 * x)) (even_mem hACA c hc))
    (CodedWord.ofBool hACA (fun x ↦ !(c x)) (not_mem hACA c hc))

noncomputable def sourceFamily (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : CodedWordFamily M S (2 : M) :=
  (ReindexAction.skewShift hACA.1.1.1).orbitFamily hACA (sourceWord hACA c hc)

theorem source_row_zero (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (b x : M) :
    ((sourceFamily hACA c hc b).row hACA 0).toBool x = c (2 * (b + x)) := by
  change (CodedWord.row hACA 0
    ((ReindexAction.skewShift hACA.1.1.1).act hACA b (sourceWord hACA c hc))).toBool x = _
  dsimp only [ReindexAction.skewShift]
  rw [ReindexAction.rowProduct_row_zero]
  simp only [sourceWord, CodedWord.row_pair_zero]
  change (CodedWord.ofBool hACA (fun x ↦ c (2 * x)) (even_mem hACA c hc)).toBool (b + x) = _
  exact CodedWord.toBool_ofBool hACA _ _ _

theorem source_row_one (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (b x : M) :
    ((sourceFamily hACA c hc b).row hACA 1).toBool x = !(c (2 * b + x)) := by
  change (CodedWord.row hACA 1
    ((ReindexAction.skewShift hACA.1.1.1).act hACA b (sourceWord hACA c hc))).toBool x = _
  dsimp only [ReindexAction.skewShift]
  rw [ReindexAction.rowProduct_row_one]
  simp only [sourceWord, CodedWord.row_pair_one]
  change (CodedWord.ofBool hACA (fun x ↦ !(c x)) (not_mem hACA c hc)).toBool (2 * b + x) = _
  exact CodedWord.toBool_ofBool hACA _ _ _

noncomputable def omega (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : WordTree M S (2 : M) 1 :=
  (sourceFamily hACA c hc).cofinalTree hACA

theorem omega_unbounded (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (omega hACA c hc).UnboundedLengths :=
  (sourceFamily hACA c hc).cofinalTree_unbounded hACA binary_width

theorem omega_invariant (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (omega hACA c hc).ForwardInvariant hACA (ReindexAction.skewShift hACA.1.1.1) :=
  (ReindexAction.skewShift hACA.1.1.1).orbit_cofinal_invariant hACA binary_width
    (sourceWord hACA c hc)

noncomputable def gamma (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : WordTree M S (2 : M) 1 :=
  (ReindexAction.skewShift hACA.1.1.1).minimalTree hACA (omega hACA c hc)
    (omega_unbounded hACA c hc)

theorem gamma_unbounded (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (gamma hACA c hc).UnboundedLengths :=
  (ReindexAction.skewShift hACA.1.1.1).minimalTree_unbounded hACA (omega hACA c hc)
    (omega_unbounded hACA c hc)

theorem gamma_invariant (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (gamma hACA c hc).ForwardInvariant hACA (ReindexAction.skewShift hACA.1.1.1) :=
  (ReindexAction.skewShift hACA.1.1.1).minimalTree_invariant hACA (omega hACA c hc)
    (omega_unbounded hACA c hc) (omega_invariant hACA c hc)

theorem gamma_returns (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (gamma hACA c hc).UniformCylinderReturns hACA (ReindexAction.skewShift hACA.1.1.1) :=
  (ReindexAction.skewShift hACA.1.1.1).minimalTree_uniform_returns hACA (omega hACA c hc)
    (omega_unbounded hACA c hc) (omega_invariant hACA c hc)

theorem gamma_dense (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (gamma hACA c hc).DenseOrbits hACA (ReindexAction.skewShift hACA.1.1.1) :=
  WordTree.UniformCylinderReturns.denseOrbits hACA binary_width _ _ (gamma_returns hACA c hc)

theorem gamma_onto (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    ∀ z : CodedWord M S (2 : M), (gamma hACA c hc).HasPath z →
      ∃ w : CodedWord M S (2 : M), (gamma hACA c hc).HasPath w ∧
        (ReindexAction.skewShift hACA.1.1.1).act hACA 1 w = z :=
  (ReindexAction.skewShift hACA.1.1.1).act_surjective_on_tree hACA binary_width _
    (gamma_unbounded hACA c hc) (gamma_invariant hACA c hc) (gamma_dense hACA c hc)

theorem gamma_cofinal (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S)
    {z : CodedWord M S (2 : M)} (hz : (gamma hACA c hc).HasPath z) :
    (sourceFamily hACA c hc).CofinalLimit z := by
  apply ((sourceFamily hACA c hc).cofinalTree_hasPath_iff hACA binary_width z).mp
  exact (ReindexAction.skewShift hACA.1.1.1).minimalTree_path_inclusion hACA _
    (omega_unbounded hACA c hc) hz

theorem gamma_padded (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S)
    {z : CodedWord M S (2 : M)} (hz : (gamma hACA c hc).HasPath z) : z.PairPadded := by
  intro p hp0 hp1
  obtain ⟨b, _, h⟩ := gamma_cofinal hACA c hc hz (p + 1) 0
  have hpad : (sourceFamily hACA c hc b).PairPadded :=
    ReindexAction.rowProduct_padded hACA _ _ b
      (CodedWord.pair_padded hACA ExpArith.two_pos _ _)
  exact (h p (ExpArith.lt_add_one p)).symm.trans (hpad p hp0 hp1)

noncomputable def base (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : WordTree M S (2 : M) 1 :=
  (CodedReindexMap.row hACA.1.1.1 0).imageTree hACA (gamma hACA c hc)

theorem base_hasPath_iff (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S)
    (f : CodedWord M S (2 : M)) :
    (base hACA c hc).HasPath f ↔
      ∃ z : CodedWord M S (2 : M), (gamma hACA c hc).HasPath z ∧ z.row hACA 0 = f :=
  (CodedReindexMap.row hACA.1.1.1 0).image_hasPath_iff hACA binary_width (gamma hACA c hc) f

theorem base_unbounded (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (base hACA c hc).UnboundedLengths :=
  ((CodedReindexMap.row hACA.1.1.1 0).image_unbounded_iff hACA binary_width _).mpr
    (gamma_unbounded hACA c hc)

theorem base_invariant (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (base hACA c hc).ForwardInvariant hACA ReindexAction.oneSidedShift :=
  (CodedReindexMap.row hACA.1.1.1 0).image_forwardInvariant hACA binary_width _
    (CodedReindexMap.row_zero_semiconjugates hACA.1.1.1 _ _) (gamma_invariant hACA c hc)

theorem base_dense (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (base hACA c hc).DenseOrbits hACA ReindexAction.oneSidedShift :=
  (CodedReindexMap.row hACA.1.1.1 0).image_denseOrbits hACA _
    (CodedReindexMap.row_zero_semiconjugates hACA.1.1.1 _ _) (gamma_dense hACA c hc)

theorem base_uniform_returns (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    (base hACA c hc).UniformCylinderReturns hACA ReindexAction.oneSidedShift :=
  (CodedReindexMap.row hACA.1.1.1 0).image_uniform_returns hACA _
    (CodedReindexMap.row_zero_semiconjugates hACA.1.1.1 _ _) (gamma_returns hACA c hc)

theorem base_onto (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    ∀ f : CodedWord M S (2 : M), (base hACA c hc).HasPath f →
      ∃ g : CodedWord M S (2 : M), (base hACA c hc).HasPath g ∧
        ReindexAction.oneSidedShift.act hACA 1 g = f :=
  (CodedReindexMap.row hACA.1.1.1 0).image_onto hACA binary_width _
    (CodedReindexMap.row_zero_semiconjugates hACA.1.1.1 _ _) (gamma_onto hACA c hc)

theorem bool_eq_of_value_eq {w v : CodedWord M S (2 : M)} {x y : M}
    (h : w x = v y) : w.toBool x = v.toBool y := by
  classical
  exact congrArg (fun t : M ↦ decide (t = 1)) h

theorem value_eq_of_bool_eq {w v : CodedWord M S (2 : M)} {x y : M}
    (h : w.toBool x = v.toBool y) : w x = v y := by
  rcases w.eq_zero_or_one x with hw | hw <;>
    rcases v.eq_zero_or_one y with hv | hv <;> simp [CodedWord.toBool, hw, hv] at h ⊢

def profileWindow (r : M) : M := rowBound 0 r + rowBound 1 r

theorem profileWindow_arith :
    ArithFunction S (fun v : Fin 1 → M ↦ profileWindow (v 0)) :=
  (ArithFunction.rowBound (.const 0) (.var 0)).add
    (ArithFunction.rowBound (.const 1) (.var 0))

theorem literal_of_agreement (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) {z : CodedWord M S (2 : M)} {b r : M}
    (h : WordAgree (sourceFamily hACA c hc b) z (profileWindow r)) :
    ∀ x ≤ r, c (2 * (b + x)) = (z.row hACA 0).toBool x ∧
      Bool.not (c (2 * b + x)) = (z.row hACA 1).toBool x := by
  intro x hx
  have h0 : (sourceFamily hACA c hc b).row hACA 0 x = z.row hACA 0 x :=
    h (mPair 0 x) ((mPair_lt_rowBound hACA.1.1.1 0 hx).trans_le le_self_add)
  have h1 : (sourceFamily hACA c hc b).row hACA 1 x = z.row hACA 1 x :=
    h (mPair 1 x) ((mPair_lt_rowBound hACA.1.1.1 1 hx).trans_le le_add_self)
  exact ⟨(source_row_zero hACA c hc b x).symm.trans (bool_eq_of_value_eq h0),
    (source_row_one hACA c hc b x).symm.trans (bool_eq_of_value_eq h1)⟩

theorem gamma_literal_sources (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) {z : CodedWord M S (2 : M)}
    (hz : (gamma hACA c hc).HasPath z) (r B : M) :
    ∃ b : M, B < b ∧ ∀ x ≤ r,
      c (2 * (b + x)) = (z.row hACA 0).toBool x ∧
        Bool.not (c (2 * b + x)) = (z.row hACA 1).toBool x := by
  obtain ⟨b, hb, h⟩ := gamma_cofinal hACA c hc hz (profileWindow r) B
  exact ⟨b, hb, literal_of_agreement hACA c hc h⟩

theorem gamma_row_identity (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) {z : CodedWord M S (2 : M)}
    (hz : (gamma hACA c hc).HasPath z) (x : M) :
    (z.row hACA 1).toBool (2 * x) = !((z.row hACA 0).toBool x) := by
  obtain ⟨b, _, h⟩ := gamma_literal_sources hACA c hc hz (2 * x) 0
  have hxx : x ≤ 2 * x := by simpa only [two_mul] using (le_self_add : x ≤ x + x)
  rw [← (h (2 * x) le_rfl).2, ← (h x hxx).1]
  congr 2
  ring

theorem gamma_exists_uniform_radius (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) :
    ∃ ρ : M → M, IsCodedFun M S ρ ∧ ∀ n : M, 0 < ρ n ∧
      ∀ z z' : CodedWord M S (2 : M), (gamma hACA c hc).HasPath z →
        (gamma hACA c hc).HasPath z' → ∀ B : M, ∃ m : M,
          B < m ∧ m ≤ B + ρ n ∧
            WordAgree ((ReindexAction.skewShift hACA.1.1.1).act hACA m z) z' n :=
  (ReindexAction.skewShift hACA.1.1.1).minimalTree_coded_uniform_returns hACA
    (omega hACA c hc) (omega_unbounded hACA c hc) (omega_invariant hACA c hc)

noncomputable def fullRadius (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : M → M :=
  Classical.choose (gamma_exists_uniform_radius hACA c hc)

theorem fullRadius_spec (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    IsCodedFun M S (fullRadius hACA c hc) ∧ ∀ n : M, 0 < fullRadius hACA c hc n ∧
      ∀ z z' : CodedWord M S (2 : M), (gamma hACA c hc).HasPath z →
        (gamma hACA c hc).HasPath z' → ∀ B : M, ∃ m : M,
          B < m ∧ m ≤ B + fullRadius hACA c hc n ∧
            WordAgree ((ReindexAction.skewShift hACA.1.1.1).act hACA m z) z' n :=
  Classical.choose_spec (gamma_exists_uniform_radius hACA c hc)

noncomputable def profileRadius (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (r : M) : M :=
  fullRadius hACA c hc (profileWindow r)

theorem profileRadius_coded (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) : IsCodedFun M S (profileRadius hACA c hc) :=
  ((ArithFunction.of_isCodedFun hACA.1.1.1 (fullRadius_spec hACA c hc).1).comp
    (fun _ ↦ fun v : Fin 1 → M ↦ profileWindow (v 0))
    (fun _ ↦ profileWindow_arith)).isCodedFun hACA

theorem profile_uniform_returns (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (r : M) :
    0 < profileRadius hACA c hc r ∧
      ∀ z z' : CodedWord M S (2 : M), (gamma hACA c hc).HasPath z →
        (gamma hACA c hc).HasPath z' → ∀ B : M, ∃ m : M,
          B < m ∧ m ≤ B + profileRadius hACA c hc r ∧
            ∀ x ≤ r,
              ((ReindexAction.skewShift hACA.1.1.1).act hACA m z).row hACA 0 x = z'.row hACA 0 x ∧
              ((ReindexAction.skewShift hACA.1.1.1).act hACA m z).row hACA 1 x = z'.row hACA 1 x := by
  have hspec := (fullRadius_spec hACA c hc).2 (profileWindow r)
  refine ⟨hspec.1, fun z z' hz hz' B ↦ ?_⟩
  obtain ⟨m, hBm, hm, hagree⟩ := hspec.2 z z' hz hz' B
  refine ⟨m, hBm, hm, fun x hx ↦ ?_⟩
  exact ⟨hagree (mPair 0 x) ((mPair_lt_rowBound hACA.1.1.1 0 hx).trans_le le_self_add),
    hagree (mPair 1 x) ((mPair_lt_rowBound hACA.1.1.1 1 hx).trans_le le_add_self)⟩

noncomputable def profileSources (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (z : CodedWord M S (2 : M))
    (r cutoff : M) : Set M :=
  (ReindexAction.skewShift hACA.1.1.1).sourceSet hACA
    (sourceWord hACA c hc) z (profileWindow r) cutoff

theorem profileSources_mem (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (z : CodedWord M S (2 : M)) (r cutoff : M) :
    profileSources hACA c hc z r cutoff ∈ S :=
  (ReindexAction.skewShift hACA.1.1.1).sourceSet_mem hACA _ _ _ _

theorem profileSources_cover (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) {z : CodedWord M S (2 : M)}
    (hz : (gamma hACA c hc).HasPath z) (r cutoff : M) :
    ForwardCover (profileSources hACA c hc z r cutoff) (profileRadius hACA c hc r) :=
  (ReindexAction.skewShift hACA.1.1.1).sourceSet_forwardCover hACA (sourceWord hACA c hc) z
    (gamma hACA c hc) (gamma_unbounded hACA c hc)
    (fun _ hw ↦ gamma_cofinal hACA c hc hw) (profileWindow r) (profileRadius hACA c hc r)
    (fun w hw ↦ (fullRadius_spec hACA c hc).2 (profileWindow r) |>.2 w z hw hz) cutoff

theorem common_patch (hACA : ModelsACA0 M S)
    (c : M → Bool) (hc : bitSet c ∈ S) (hNo : ¬ HasOrdinarySolution S c) (L : M) :
    ∃ p : M, ∃ β : CodedWord M S (2 : M), ∃ E : Set M, ∃ R : M,
      (base hACA c hc).Live p ∧ E ∈ S ∧ (∀ e ∈ E, 0 < e) ∧
      0 < R ∧ ForwardCover E R ∧
      ∀ w : CodedWord M S (2 : M), (base hACA c hc).HasPath w →
        NodeAgrees 1 p w → ∀ e ∈ E, ∀ x : M, 0 < x → x ≤ L →
          c (2 * (e + x)) = w.toBool x ∧ w (e + x) = β x := by
  obtain ⟨N, B, p, hLN, hp, hlen, href⟩ := occurrence_reflection_local hACA c hc hNo
    (base hACA c hc) (base_unbounded hACA c hc) L
  obtain ⟨f₀, hf₀, hpf₀⟩ := (base hACA c hc).exists_path_of_live hACA hp
  obtain ⟨z, hz, hrow⟩ := (base_hasPath_iff hACA c hc f₀).mp hf₀
  let β := z.row hACA 1
  let E := profileSources hACA c hc z N B
  let R := profileRadius hACA c hc N
  refine ⟨p, β, E, R, hp, profileSources_mem hACA c hc z N B, ?_,
    (fullRadius_spec hACA c hc).2 (profileWindow N) |>.1,
    profileSources_cover hACA c hc hz N B, ?_⟩
  · intro e he
    exact lt_of_le_of_lt zero_le he.1
  · intro w hw hpw e he x hx hxL
    have hsource : EvenPrefixSource c w.toBool e N := by
      intro y _ hyN
      have hylen : y < mUnpair1 p := hyN.trans_lt hlen
      have hfw : f₀ y = w y := (hpf₀ y hylen).symm.trans (hpw y hylen)
      have hrowBool : (z.row hACA 0).toBool y = f₀.toBool y :=
        congrArg (fun v : CodedWord M S (2 : M) ↦ v.toBool y) hrow
      exact ((literal_of_agreement hACA c hc he.2) y hyN).1.trans
        (hrowBool.trans (bool_eq_of_value_eq hfw))
    have hreflect := href w hw hpw e he.1 hsource x hx hxL
    have hsecond := ((literal_of_agreement hACA c hc he.2) x (hxL.trans hLN)).2
    exact ⟨hsource x hx (hxL.trans hLN), value_eq_of_bool_eq (hreflect.trans hsecond)⟩

end Direct

end BoundedHindman
