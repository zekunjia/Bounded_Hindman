import Bounded_Hindman.TreeCompactness
import Bounded_Hindman.ArithRecursion

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace WordTree

theorem exists_live_extension_avoiding (hACA : ModelsACA0 M S) {r K : M}
    (T U : WordTree M S r K) {p : M} {w : CodedWord M S r}
    (hw : T.HasPath w) (hpw : NodeAgrees K p w) (hUw : ¬ U.HasPath w) :
    ∃ q : M, T.Live q ∧ IsSeqPrefixM K p q ∧
      mUnpair1 p < mUnpair1 q ∧ q ∉ U.nodes := by
  classical
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  obtain ⟨n, hn⟩ : ∃ n : M, ¬ ∃ c : M,
      WordPrefix K w n c ∧ mPair n c ∈ U.nodes := by
    simpa only [HasPath, not_forall] using hUw
  obtain ⟨c, hc, _⟩ := hw n
  have hcU : mPair n c ∉ U.nodes := fun hcU ↦ hn ⟨c, hc, hcU⟩
  let N := max (mUnpair1 p + 1) n
  obtain ⟨d, hd, _⟩ := hw N
  have hdw : NodeAgrees K (mPair N d) w :=
    (nodeAgrees_pair_iff hI0 w).mpr hd.2
  have hpN : mUnpair1 p < N :=
    (ExpArith.lt_add_one _).trans_le (le_max_left _ _)
  have hnN : n ≤ N := le_max_right _ _
  refine ⟨mPair N d, T.live_of_path hACA (hd.isCodedSeq hI0) hw hdw, ?_, ?_, ?_⟩
  · rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨hpN.le, fun i hi ↦ (hpw i hi).trans (hd.2 i (hi.trans hpN)).symm⟩
  · rwa [mUnpair1_mPair hI0]
  · intro hdU
    apply hcU
    apply U.prefix_closed (mPair n c) (mPair N d) (hc.isCodedSeq hI0) hdU
    rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨hnN, fun i hi ↦ (hc.2 i hi).trans (hd.2 i (hi.trans_le hnN)).symm⟩

end WordTree

namespace CodedBaire

def AvoidExtension {r K : M} (T : WordTree M S r K)
    (F : WordTreeFamily M S r K) (i p q : M) : Prop :=
  T.Live q ∧ IsSeqPrefixM K p q ∧
    mUnpair1 p < mUnpair1 q ∧ q ∉ (F i).nodes

theorem avoidExtension_definable (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (F : WordTreeFamily M S r K) :
    ArithDefinable S (fun v : Fin 3 → M ↦ AvoidExtension T F (v 0) (v 1) (v 2)) := by
  have hlive := T.live_definable hI0 (ArithFunction.var (2 : Fin 3))
  have hpre := ArithDefinable.seqPrefix hI0
    (ArithFunction.const K) (ArithFunction.var (1 : Fin 3)) (ArithFunction.var 2)
  have hlen := (ArithFunction.mUnpair1 hI0 (ArithFunction.var (1 : Fin 3))).lt
    (ArithFunction.mUnpair1 hI0 (ArithFunction.var 2))
  have hmem := F.member_definable hI0
    (ArithFunction.var (0 : Fin 3)) (ArithFunction.var 2)
  exact hlive.and (hpre.and (hlen.and hmem.not))

theorem exists_path_avoiding (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (F : WordTreeFamily M S r K)
    (hT : T.UnboundedLengths)
    (hext : ∀ i p : M, T.Live p → ∃ q : M, AvoidExtension T F i p q) :
    ∃ w : CodedWord M S r, T.HasPath w ∧ ∀ i : M, ¬ (F i).HasPath w := by
  classical
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  have hstepRel : ArithDefinable S (fun v : Fin 3 → M ↦
      T.Live (v 1) → AvoidExtension T F (v 0) (v 1) (v 2)) :=
    (T.live_definable hI0 (ArithFunction.var 1)).imp
      (avoidExtension_definable hI0 T F)
  have htotal (v : Fin 2 → M) : ∃ q : M,
      (fun z : Fin 3 → M ↦ T.Live (z 1) →
        AvoidExtension T F (z 0) (z 1) (z 2)) (Fin.snoc v q) := by
    by_cases hv : T.Live (v 1)
    · obtain ⟨q, hq⟩ := hext (v 0) (v 1) hv
      exact ⟨q, by simpa [Fin.snoc] using (fun _ : T.Live (v 1) ↦ hq)⟩
    · exact ⟨0, by simpa [Fin.snoc] using (fun h : T.Live (v 1) ↦ (hv h).elim)⟩
  obtain ⟨f, hf, hf_spec⟩ := hstepRel.exists_least_function hACA htotal
  let step : M → M → M := fun i p ↦ f ![i, p]
  have hstep : ArithFunction S (fun v : Fin 2 → M ↦ step (v 0) (v 1)) := by
    apply hf.congr
    intro v
    congr 1
    funext j
    fin_cases j <;> rfl
  have hstep_spec (i p : M) (hp : T.Live p) : AvoidExtension T F i p (step i p) := by
    have h := (hf_spec ![i, p]).1
    simpa [Fin.snoc, step] using h hp
  obtain ⟨w₀, hw₀⟩ := T.hasPath_of_unbounded hACA hT
  obtain ⟨c₀, hc₀, _⟩ := hw₀ 0
  let p₀ := mPair (0 : M) c₀
  have hp₀ : T.Live p₀ := T.live_of_path hACA (hc₀.isCodedSeq hI0) hw₀
    ((nodeAgrees_pair_iff hI0 w₀).mpr hc₀.2)
  obtain ⟨u, hu, hu₀, hus⟩ := exists_arith_recursion hACA step hstep p₀
  have huf := ArithFunction.of_isCodedFun hI0 hu
  have hInv : ArithDefinable S (fun v : Fin 1 → M ↦
      T.Live (u (v 0)) ∧ ∀ j : M, j ≤ v 0 → IsSeqPrefixM K (u j) (u (v 0))) := by
    have hpre := ArithDefinable.seqPrefix hI0 (ArithFunction.const K)
      (huf.reindex ![(1 : Fin 2)]) (huf.reindex ![(0 : Fin 2)])
    have hle : ArithDefinable S (fun v : Fin 2 → M ↦ v 1 ≤ v 0) :=
      (ArithFunction.var (1 : Fin 2)).le (ArithFunction.var 0)
    exact ((T.live_definable hI0 huf).and (hle.imp hpre).all).congr
      (fun v ↦ by simp [Fin.snoc])
  have hInv₀ : T.Live (u 0) ∧ ∀ j : M, j ≤ 0 → IsSeqPrefixM K (u j) (u 0) := by
    refine ⟨hu₀.symm ▸ hp₀, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := le_antisymm hj zero_le
    rw [hj0]
    exact seqPrefix_refl K (u 0)
  have hInvs (i : M)
      (hi : T.Live (u i) ∧ ∀ j : M, j ≤ i → IsSeqPrefixM K (u j) (u i)) :
      T.Live (u (i + 1)) ∧ ∀ j : M, j ≤ i + 1 → IsSeqPrefixM K (u j) (u (i + 1)) := by
    have he : AvoidExtension T F i (u i) (u (i + 1)) := by
      rw [hus]
      exact hstep_spec i (u i) hi.1
    refine ⟨he.1, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact seqPrefix_trans (hi.2 j (ExpArith.lt_add_one_iff.mp hj)) he.2.1
    · exact seqPrefix_refl K (u (i + 1))
  have hInvAll (i : M) : T.Live (u i) ∧
      ∀ j : M, j ≤ i → IsSeqPrefixM K (u j) (u i) := hInv.induction hACA hInv₀ hInvs i
  let G : WordTreeFamily M S r K := {
    tree := fun i ↦ T.cylinder hACA (u i)
    coded := by
      have hfst := ArithFunction.mUnpair1 hI0 (ArithFunction.var (0 : Fin 1))
      have hsnd := ArithFunction.mUnpair2 hI0 (ArithFunction.var (0 : Fin 1))
      have hval := huf.comp ![(fun v : Fin 1 → M ↦ mUnpair1 (v 0))]
        (fun j ↦ by fin_cases j; exact hfst)
      exact ((hsnd.mem T.coded).and
        (ArithDefinable.nodeCompatible hI0 (ArithFunction.const K) hval hsnd)).comprehension hACA
  }
  have hGdec : G.Decreasing := by
    intro i j hij q hq
    have hpre := (hInvAll j).2 i hij
    refine ⟨hq.1, fun k hki hkq ↦ ?_⟩
    exact (hpre.2 k hki).trans (hq.2 k (hki.trans_le hpre.1) hkq)
  have hGU (i : M) : (G i).UnboundedLengths := by
    intro n
    obtain ⟨q, hq, hn, hcomp⟩ := (hInvAll i).1.2 n
    exact ⟨q, ⟨hq, hcomp⟩, hn⟩
  obtain ⟨w, hw⟩ := G.exists_common_path hACA hGdec hGU
  have hwT : T.HasPath w := ((T.hasPath_cylinder_iff hACA (u 0) w).mp (hw 0)).1
  refine ⟨w, hwT, fun i hFi ↦ ?_⟩
  have he : AvoidExtension T F i (u i) (u (i + 1)) := by
    rw [hus]
    exact hstep_spec i (u i) (hInvAll i).1
  have hmatch := ((T.hasPath_cylinder_iff hACA (u (i + 1)) w).mp (hw (i + 1))).2
  exact he.2.2.2 ((F i).mem_of_hasPath hI0 hFi he.1.1 hmatch)

end CodedBaire

namespace WordTree

def CylinderIncluded {r K : M} (T U : WordTree M S r K) (p : M) : Prop :=
  ∀ q : M, T.Live q → IsSeqPrefixM K p q → q ∈ U.nodes

theorem cylinderIncluded_iff (hACA : ModelsACA0 M S) {r K : M}
    (T U : WordTree M S r K) (p : M) :
    T.CylinderIncluded U p ↔ ∀ w : CodedWord M S r,
      T.HasPath w → NodeAgrees K p w → U.HasPath w := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  constructor
  · intro hinc w hw hpw n
    obtain ⟨c, hc, _⟩ := hw n
    let d := max (mUnpair1 p) n
    obtain ⟨e, he, _⟩ := hw d
    have hpe : IsSeqPrefixM K p (mPair d e) := by
      rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      exact ⟨le_max_left _ _, fun x hx ↦ (hpw x hx).trans
        (he.2 x (hx.trans_le (le_max_left _ _))).symm⟩
    have heU := hinc (mPair d e)
      (T.live_of_path hACA (he.isCodedSeq hI0) hw
        ((nodeAgrees_pair_iff hI0 w).mpr he.2)) hpe
    refine ⟨c, hc, U.prefix_closed (mPair n c) (mPair d e) (hc.isCodedSeq hI0) heU ?_⟩
    rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨le_max_right _ _, fun x hx ↦ (hc.2 x hx).trans
      (he.2 x (hx.trans_le (le_max_right _ _))).symm⟩
  · intro hinc q hq hpq
    obtain ⟨w, hw, hqw⟩ := T.exists_path_of_live hACA hq
    have hpw : NodeAgrees K p w := fun x hx ↦
      (hpq.2 x hx).trans (hqw x (hx.trans_le hpq.1))
    exact U.mem_of_hasPath hI0 (hinc w hw hpw) hq.1 hqw

theorem cylinderIncluded_definable (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) (F : WordTreeFamily M S r K) {n : ℕ}
    {i p : (Fin n → M) → M} (hi : ArithFunction S i) (hp : ArithFunction S p) :
    ArithDefinable S (fun v ↦ T.CylinderIncluded (F (i v)) (p v)) := by
  have hq : ArithFunction S (fun v : Fin (n + 1) → M ↦ v (Fin.last n)) :=
    ArithFunction.var _
  have hlive := T.live_definable hI0 hq
  have hpre := ArithDefinable.seqPrefix hI0 (ArithFunction.const K)
    (hp.reindex Fin.castSucc) hq
  have hmem := F.member_definable hI0 (hi.reindex Fin.castSucc) hq
  exact (hlive.imp (hpre.imp hmem)).all.congr (fun v ↦ by
    simp only [CylinderIncluded, Fin.snoc_comp_castSucc, Fin.snoc_last])

theorem exists_cylinder_of_closed_cover (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (F : WordTreeFamily M S r K)
    (hT : T.UnboundedLengths)
    (hcover : ∀ w : CodedWord M S r, T.HasPath w → ∃ i : M, (F i).HasPath w) :
    ∃ i p : M, T.Live p ∧ ∀ w : CodedWord M S r,
      T.HasPath w → NodeAgrees K p w → (F i).HasPath w := by
  classical
  by_contra hn
  have hmiss (i p : M) (hp : T.Live p) :
      ∃ w : CodedWord M S r, T.HasPath w ∧ NodeAgrees K p w ∧ ¬ (F i).HasPath w := by
    by_contra hm
    apply hn
    refine ⟨i, p, hp, fun w hw hwp ↦ ?_⟩
    by_contra hFw
    exact hm ⟨w, hw, hwp, hFw⟩
  have hext (i p : M) (hp : T.Live p) :
      ∃ q : M, CodedBaire.AvoidExtension T F i p q := by
    obtain ⟨w, hw, hpw, hFw⟩ := hmiss i p hp
    exact T.exists_live_extension_avoiding hACA (F i) hw hpw hFw
  obtain ⟨w, hw, hmissAll⟩ := CodedBaire.exists_path_avoiding hACA T F hT hext
  obtain ⟨i, hi⟩ := hcover w hw
  exact hmissAll i hi

end WordTree

end BoundedHindman
