import Bounded_Hindman.OccurrenceReflection
import Bounded_Hindman.CodedBaire
import Bounded_Hindman.BinaryWords

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace Occurrence

def ReflectionNode (A : Set M) (K L N B q : M) : Prop :=
  ∀ b : M, B < b → N < mUnpair1 q → b + L < mUnpair1 q →
    (∀ x : M, 0 < x → x ≤ N →
      (2 * (b + x) ∈ A ↔ seqAt K (mUnpair2 q) x = 1)) →
    ∀ x : M, 0 < x → x ≤ L →
      (seqAt K (mUnpair2 q) (b + x) = 1 ↔ 2 * b + x ∉ A)

def WordReflection (A : Set M) (L N B : M) (w : CodedWord M S (2 : M)) : Prop :=
  ∀ b : M, B < b →
    (∀ x : M, 0 < x → x ≤ N → (2 * (b + x) ∈ A ↔ w x = 1)) →
    ∀ x : M, 0 < x → x ≤ L → (w (b + x) = 1 ↔ 2 * b + x ∉ A)

theorem bool_source_iff (c : M → Bool) (w : CodedWord M S (2 : M)) (b x : M) :
    (2 * (b + x) ∈ bitSet c ↔ w x = 1) ↔ c (2 * (b + x)) = w.toBool x := by
  rw [← w.toBool_true_iff x]
  exact Affine.bool_eq_iff_true _ _

theorem bool_reflected_iff (c : M → Bool) (w : CodedWord M S (2 : M)) (b x : M) :
    (w (b + x) = 1 ↔ 2 * b + x ∉ bitSet c) ↔
      w.toBool (b + x) = !(c (2 * b + x)) := by
  rw [← w.toBool_true_iff (b + x)]
  change ((w.toBool (b + x) = true ↔ ¬ c (2 * b + x) = true) ↔ _)
  cases w.toBool (b + x) <;> cases c (2 * b + x) <;> decide

theorem wordReflection_iff (c : M → Bool) (w : CodedWord M S (2 : M)) (L N B : M) :
    WordReflection (bitSet c) L N B w ↔ ReflectionThrough c w.toBool L N B := by
  simp only [WordReflection, ReflectionThrough, EvenPrefixSource,
    bool_source_iff, bool_reflected_iff]

theorem reflectionNode_prefix {A : Set M} {K L N B p q : M}
    (hq : ReflectionNode A K L N B q) (hpq : IsSeqPrefixM K p q) :
    ReflectionNode A K L N B p := by
  intro b hb hN hbL hs x hx hxL
  have hs' : ∀ y : M, 0 < y → y ≤ N →
      (2 * (b + y) ∈ A ↔ seqAt K (mUnpair2 q) y = 1) := by
    intro y hy hyN
    rw [← hpq.2 y (hyN.trans_lt hN)]
    exact hs y hy hyN
  have h := hq b hb (hN.trans_le hpq.1) (hbL.trans_le hpq.1) hs' x hx hxL
  rw [hpq.2 (b + x) ((add_le_add le_rfl hxL).trans_lt hbL)]
  exact h

theorem reflectionNode_arith (hI0 : ModelsISigma 0 M S)
    (A : Set M) (hA : A ∈ S) (K L : M) :
    ArithDefinable S (fun v : Fin 3 → M ↦ ReflectionNode A K L (v 0) (v 1) (v 2)) := by
  have hc : ArithFunction S (fun v : Fin 5 → M ↦ mUnpair2 (v 2)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 2)
  have hsourcePos : ArithFunction S (fun v : Fin 5 → M ↦ 2 * (v 3 + v 4)) :=
    (ArithFunction.const 2).mul ((ArithFunction.var 3).add (ArithFunction.var 4))
  have hsourceVal : ArithFunction S (fun v : Fin 5 → M ↦ seqAt K (mUnpair2 (v 2)) (v 4)) :=
    ArithFunction.seqAt hI0 (ArithFunction.const K) hc (ArithFunction.var 4)
  have hsource : ArithDefinable S (fun v : Fin 4 → M ↦
      ∀ x : M, 0 < x → x ≤ v 0 →
        (2 * (v 3 + x) ∈ A ↔ seqAt K (mUnpair2 (v 2)) x = 1)) := by
    exact (((ArithFunction.const 0).lt (ArithFunction.var (4 : Fin 5))).imp
      (((ArithFunction.var 4).le (ArithFunction.var 0)).imp
        ((hsourcePos.mem hA).iff (hsourceVal.eq (ArithFunction.const 1))))).all.congr
          (fun v ↦ by simp [Fin.snoc]; rfl)
  have houtPos : ArithFunction S (fun v : Fin 5 → M ↦ 2 * v 3 + v 4) :=
    ((ArithFunction.const 2).mul (ArithFunction.var 3)).add (ArithFunction.var 4)
  have houtVal : ArithFunction S (fun v : Fin 5 → M ↦
      seqAt K (mUnpair2 (v 2)) (v 3 + v 4)) :=
    ArithFunction.seqAt hI0 (ArithFunction.const K) hc
      ((ArithFunction.var 3).add (ArithFunction.var 4))
  have hout : ArithDefinable S (fun v : Fin 4 → M ↦
      ∀ x : M, 0 < x → x ≤ L →
        (seqAt K (mUnpair2 (v 2)) (v 3 + x) = 1 ↔ 2 * v 3 + x ∉ A)) := by
    exact (((ArithFunction.const 0).lt (ArithFunction.var (4 : Fin 5))).imp
      (((ArithFunction.var 4).le (ArithFunction.const L)).imp
        ((houtVal.eq (ArithFunction.const 1)).iff (houtPos.mem hA).not))).all.congr
          (fun v ↦ by simp [Fin.snoc]; rfl)
  have hlen : ArithFunction S (fun v : Fin 4 → M ↦ mUnpair1 (v 2)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 2)
  have hbound : ArithDefinable S (fun v : Fin 4 → M ↦ v 1 < v 3) :=
    (ArithFunction.var 1).lt (ArithFunction.var 3)
  have hN := (ArithFunction.var (0 : Fin 4)).lt hlen
  have hbL := ((ArithFunction.var (3 : Fin 4)).add (ArithFunction.const L)).lt hlen
  exact (hbound.imp (hN.imp (hbL.imp (hsource.imp hout)))).all.congr
    (fun v ↦ by simp [ReflectionNode, Fin.snoc]; rfl)

theorem reflectionNode_arith_uniform (hI0 : ModelsISigma 0 M S)
    (A : Set M) (hA : A ∈ S) (K : M) :
    ArithDefinable S (fun v : Fin 4 → M ↦ ReflectionNode A K (v 0) (v 1) (v 2) (v 3)) := by
  have hc : ArithFunction S (fun v : Fin 6 → M ↦ mUnpair2 (v 3)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 3)
  have hsourcePos : ArithFunction S (fun v : Fin 6 → M ↦ 2 * (v 4 + v 5)) :=
    (ArithFunction.const 2).mul ((ArithFunction.var 4).add (ArithFunction.var 5))
  have hsourceVal : ArithFunction S (fun v : Fin 6 → M ↦ seqAt K (mUnpair2 (v 3)) (v 5)) :=
    ArithFunction.seqAt hI0 (ArithFunction.const K) hc (ArithFunction.var 5)
  have hsource : ArithDefinable S (fun v : Fin 5 → M ↦
      ∀ x : M, 0 < x → x ≤ v 1 →
        (2 * (v 4 + x) ∈ A ↔ seqAt K (mUnpair2 (v 3)) x = 1)) := by
    exact (((ArithFunction.const 0).lt (ArithFunction.var (5 : Fin 6))).imp
      (((ArithFunction.var 5).le (ArithFunction.var 1)).imp
        ((hsourcePos.mem hA).iff (hsourceVal.eq (ArithFunction.const 1))))).all.congr
          (fun v ↦ by simp [Fin.snoc]; rfl)
  have houtPos : ArithFunction S (fun v : Fin 6 → M ↦ 2 * v 4 + v 5) :=
    ((ArithFunction.const 2).mul (ArithFunction.var 4)).add (ArithFunction.var 5)
  have houtVal : ArithFunction S (fun v : Fin 6 → M ↦
      seqAt K (mUnpair2 (v 3)) (v 4 + v 5)) :=
    ArithFunction.seqAt hI0 (ArithFunction.const K) hc
      ((ArithFunction.var 4).add (ArithFunction.var 5))
  have hout : ArithDefinable S (fun v : Fin 5 → M ↦
      ∀ x : M, 0 < x → x ≤ v 0 →
        (seqAt K (mUnpair2 (v 3)) (v 4 + x) = 1 ↔ 2 * v 4 + x ∉ A)) := by
    exact (((ArithFunction.const 0).lt (ArithFunction.var (5 : Fin 6))).imp
      (((ArithFunction.var 5).le (ArithFunction.var 0)).imp
        ((houtVal.eq (ArithFunction.const 1)).iff (houtPos.mem hA).not))).all.congr
          (fun v ↦ by simp [Fin.snoc]; rfl)
  have hlen : ArithFunction S (fun v : Fin 5 → M ↦ mUnpair1 (v 3)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 3)
  have hbound : ArithDefinable S (fun v : Fin 5 → M ↦ v 2 < v 4) :=
    (ArithFunction.var 2).lt (ArithFunction.var 4)
  have hN := (ArithFunction.var (1 : Fin 5)).lt hlen
  have hbL := ((ArithFunction.var (4 : Fin 5)).add (ArithFunction.var 0)).lt hlen
  exact (hbound.imp (hN.imp (hbL.imp (hsource.imp hout)))).all.congr
    (fun v ↦ by simp [ReflectionNode, Fin.snoc]; rfl)

def reflectionTree (hACA : ModelsACA0 M S) {K : M}
    (T : WordTree M S (2 : M) K) (A : Set M) (hA : A ∈ S) (L N B : M) :
    WordTree M S (2 : M) K where
  nodes := {q | q ∈ T.nodes ∧ ReflectionNode A K L N B q}
  coded := by
    have h := (reflectionNode_arith hACA.1.1.1 A hA K L).comp
      ![(fun _ : Fin 1 → M ↦ N), (fun _ : Fin 1 → M ↦ B), (fun v : Fin 1 → M ↦ v 0)]
      (fun i ↦ by fin_cases i; exact ArithFunction.const N
                  exact ArithFunction.const B
                  exact ArithFunction.var 0)
    exact ((ArithDefinable.mem T.coded (0 : Fin 1)).and h).comprehension hACA
  valid := fun q hq ↦ T.valid q hq.1
  prefix_closed := fun p q hp hq hpq ↦
    ⟨T.prefix_closed p q hp hq.1 hpq, reflectionNode_prefix hq.2 hpq⟩

theorem hasPath_reflectionTree_iff (hACA : ModelsACA0 M S) {K : M}
    (T : WordTree M S (2 : M) K) (A : Set M) (hA : A ∈ S) (L N B : M)
    (w : CodedWord M S (2 : M)) :
    (reflectionTree hACA T A hA L N B).HasPath w ↔ T.HasPath w ∧ WordReflection A L N B w := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  constructor
  · intro hw
    refine ⟨fun n ↦ ?_, fun b hb hs x hx hxL ↦ ?_⟩
    · obtain ⟨c, hc, hcT, _⟩ := hw n
      exact ⟨c, hc, hcT⟩
    · let d := max N (b + L) + 1
      obtain ⟨c, hc, _, hcR⟩ := hw d
      have hNd : N < d := (le_max_left _ _).trans_lt (ExpArith.lt_add_one _)
      have hbLd : b + L < d := (le_max_right _ _).trans_lt (ExpArith.lt_add_one _)
      have hsource : ∀ y : M, 0 < y → y ≤ N →
          (2 * (b + y) ∈ A ↔ seqAt K (mUnpair2 (mPair d c)) y = 1) := by
        intro y hy hyN
        rw [mUnpair2_mPair hI0, hc.2 y (hyN.trans_lt hNd)]
        exact hs y hy hyN
      have href := hcR b hb (by rwa [mUnpair1_mPair hI0])
        (by rwa [mUnpair1_mPair hI0]) hsource x hx hxL
      rw [mUnpair2_mPair hI0, hc.2 (b + x) ((add_le_add le_rfl hxL).trans_lt hbLd)] at href
      exact href
  · rintro ⟨hw, hr⟩ n
    obtain ⟨c, hc, hcT⟩ := hw n
    refine ⟨c, hc, hcT, fun b hb hN hbL hs x hx hxL ↦ ?_⟩
    rw [mUnpair1_mPair hI0] at hN hbL
    have hsource : ∀ y : M, 0 < y → y ≤ N → (2 * (b + y) ∈ A ↔ w y = 1) := by
      intro y hy hyN
      have h := hs y hy hyN
      rwa [mUnpair2_mPair hI0, hc.2 y (hyN.trans_lt hN)] at h
    rw [mUnpair2_mPair hI0, hc.2 (b + x) ((add_le_add le_rfl hxL).trans_lt hbL)]
    exact hr b hb hsource x hx hxL

noncomputable def reflectionFamily (hACA : ModelsACA0 M S) {K : M}
    (T : WordTree M S (2 : M) K) (A : Set M) (hA : A ∈ S) (L : M) :
    WordTreeFamily M S (2 : M) K where
  tree i := reflectionTree hACA T A hA L (L + mUnpair1 i) (mUnpair2 i)
  coded := by
    have hfst : ArithFunction S (fun v : Fin 1 → M ↦ mUnpair1 (v 0)) :=
      ArithFunction.mUnpair1 hACA.1.1.1 (ArithFunction.var 0)
    have hN := (ArithFunction.const L).add (ArithFunction.mUnpair1 hACA.1.1.1 hfst)
    have hB := ArithFunction.mUnpair2 hACA.1.1.1 hfst
    have hq : ArithFunction S (fun v : Fin 1 → M ↦ mUnpair2 (v 0)) :=
      ArithFunction.mUnpair2 hACA.1.1.1 (ArithFunction.var 0)
    have hr := (reflectionNode_arith hACA.1.1.1 A hA K L).comp
      ![(fun v : Fin 1 → M ↦ L + mUnpair1 (mUnpair1 (v 0))),
        (fun v : Fin 1 → M ↦ mUnpair2 (mUnpair1 (v 0))),
        (fun v : Fin 1 → M ↦ mUnpair2 (v 0))]
      (fun i ↦ by fin_cases i; exact hN
                  exact hB
                  exact hq)
    exact ((hq.mem T.coded).and hr).comprehension hACA

end Occurrence

theorem occurrence_reflection_local (hACA : ModelsACA0 M S) {K : M}
    (c : M → Bool) (hc : bitSet c ∈ S) (hNo : ¬ HasOrdinarySolution S c)
    (T : WordTree M S (2 : M) K) (hT : T.UnboundedLengths) (L : M) :
    ∃ N B p : M, L ≤ N ∧ T.Live p ∧ N < mUnpair1 p ∧
      ∀ w : CodedWord M S (2 : M), T.HasPath w → NodeAgrees K p w →
        ReflectionThrough c w.toBool L N B := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  let F := Occurrence.reflectionFamily hACA T (bitSet c) hc L
  have hcover (w : CodedWord M S (2 : M)) (hw : T.HasPath w) :
      ∃ i : M, (F i).HasPath w := by
    obtain ⟨N, _, B, hR⟩ := occurrence_reflection hACA c w.toBool hc (w.toBool_mem hACA) hNo L
    refine ⟨mPair N B, ?_⟩
    change (Occurrence.reflectionTree hACA T (bitSet c) hc L
      (L + mUnpair1 (mPair N B)) (mUnpair2 (mPair N B))).HasPath w
    rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    apply (Occurrence.hasPath_reflectionTree_iff hACA T (bitSet c) hc L (L + N) B w).mpr
    refine ⟨hw, (Occurrence.wordReflection_iff c w L (L + N) B).mpr ?_⟩
    intro b hb hs x hx hxL
    exact hR b hb (fun y hy hyN ↦ hs y hy (hyN.trans le_add_self)) x hx hxL
  obtain ⟨i, p, hp, hinc⟩ := T.exists_cylinder_of_closed_cover hACA F hT hcover
  let N := L + mUnpair1 i
  let B := mUnpair2 i
  obtain ⟨w₀, hw₀, hpw₀⟩ := T.exists_path_of_live hACA hp
  let d := max (mUnpair1 p) (N + 1)
  obtain ⟨q, hq, _⟩ := hw₀ d
  have hpq : IsSeqPrefixM K p (mPair d q) := by
    rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨le_max_left _ _, fun x hx ↦ (hpw₀ x hx).trans
      (hq.2 x (hx.trans_le (le_max_left _ _))).symm⟩
  refine ⟨N, B, mPair d q, le_self_add,
    T.live_of_path hACA (hq.isCodedSeq hI0) hw₀
      ((nodeAgrees_pair_iff hI0 w₀).mpr hq.2), ?_, ?_⟩
  · rw [mUnpair1_mPair hI0]
    exact (ExpArith.lt_add_one N).trans_le (le_max_right _ _)
  · intro w hw hqw
    have hpw : NodeAgrees K p w := fun x hx ↦
      (hpq.2 x hx).trans (hqw x (hx.trans_le hpq.1))
    have hFi := hinc w hw hpw
    have hr := (Occurrence.hasPath_reflectionTree_iff hACA T (bitSet c) hc L N B w).mp hFi
    exact (Occurrence.wordReflection_iff c w L N B).mp hr.2

namespace Occurrence

def LocalCertificate (hACA : ModelsACA0 M S) {K : M}
    (c : M → Bool) (hc : bitSet c ∈ S) (T : WordTree M S (2 : M) K)
    (L N B p : M) : Prop :=
  L ≤ N ∧ T.Live p ∧ N < mUnpair1 p ∧
    T.CylinderIncluded (reflectionTree hACA T (bitSet c) hc L N B) p

theorem localCertificate_arith (hACA : ModelsACA0 M S) {K : M}
    (c : M → Bool) (hc : bitSet c ∈ S) (T : WordTree M S (2 : M) K) :
    ArithDefinable S (fun v : Fin 4 → M ↦
      LocalCertificate hACA c hc T (v 0) (v 1) (v 2) (v 3)) := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  have hlive := T.live_definable hI0 (ArithFunction.var (3 : Fin 4))
  have hLN : ArithDefinable S (fun v : Fin 4 → M ↦ v 0 ≤ v 1) :=
    (ArithFunction.var 0).le (ArithFunction.var 1)
  have hlen := (ArithFunction.var (1 : Fin 4)).lt
    (ArithFunction.mUnpair1 hI0 (ArithFunction.var 3))
  have hpre := ArithDefinable.seqPrefix hI0 (ArithFunction.const K)
    (ArithFunction.var (3 : Fin 5)) (ArithFunction.var 4)
  have hr := (reflectionNode_arith_uniform hI0 (bitSet c) hc K).reindex
    ![(0 : Fin 5), 1, 2, 4]
  have hmem := (ArithDefinable.mem T.coded (4 : Fin 5)).and hr
  have hinc := ((T.live_definable hI0 (ArithFunction.var (4 : Fin 5))).imp
    (hpre.imp hmem)).all
  exact (hLN.and (hlive.and (hlen.and hinc))).congr (fun v ↦ by
    simp [LocalCertificate, WordTree.CylinderIncluded, reflectionTree, Fin.snoc]
    intro _ _ _
    rfl)

theorem LocalCertificate.reflection (hACA : ModelsACA0 M S) {K : M}
    {c : M → Bool} {hc : bitSet c ∈ S} {T : WordTree M S (2 : M) K}
    {L N B p : M} (h : LocalCertificate hACA c hc T L N B p)
    {w : CodedWord M S (2 : M)} (hw : T.HasPath w) (hpw : NodeAgrees K p w) :
    ReflectionThrough c w.toBool L N B := by
  have hR := (T.cylinderIncluded_iff hACA
    (reflectionTree hACA T (bitSet c) hc L N B) p).mp h.2.2.2 w hw hpw
  exact (wordReflection_iff c w L N B).mp
    ((hasPath_reflectionTree_iff hACA T (bitSet c) hc L N B w).mp hR).2

end Occurrence

theorem occurrence_reflection_local_uniform (hACA : ModelsACA0 M S) {K : M}
    (c : M → Bool) (hc : bitSet c ∈ S) (hNo : ¬ HasOrdinarySolution S c)
    (T : WordTree M S (2 : M) K) (hT : T.UnboundedLengths) :
    ∃ a : M → M, IsCodedFun M S a ∧ ∀ L : M,
      Occurrence.LocalCertificate hACA c hc T L (mUnpair1 (a L))
        (mUnpair1 (mUnpair2 (a L))) (mUnpair2 (mUnpair2 (a L))) := by
  have hI0 : ModelsISigma 0 M S := hACA.1.1.1
  let R : M → M → Prop := fun L z ↦ Occurrence.LocalCertificate hACA c hc T L
    (mUnpair1 z) (mUnpair1 (mUnpair2 z)) (mUnpair2 (mUnpair2 z))
  have hfst : ArithFunction S (fun v : Fin 2 → M ↦ mUnpair1 (v 1)) :=
    ArithFunction.mUnpair1 hI0 (ArithFunction.var 1)
  have hsnd : ArithFunction S (fun v : Fin 2 → M ↦ mUnpair2 (v 1)) :=
    ArithFunction.mUnpair2 hI0 (ArithFunction.var 1)
  have hR : ArithDefinable S (fun v : Fin 2 → M ↦ R (v 0) (v 1)) :=
    (Occurrence.localCertificate_arith hACA c hc T).comp
      ![(fun v : Fin 2 → M ↦ v 0),
        (fun v : Fin 2 → M ↦ mUnpair1 (v 1)),
        (fun v : Fin 2 → M ↦ mUnpair1 (mUnpair2 (v 1))),
        (fun v : Fin 2 → M ↦ mUnpair2 (mUnpair2 (v 1)))]
      (fun i ↦ by fin_cases i; exact ArithFunction.var 0
                  exact hfst
                  exact ArithFunction.mUnpair1 hI0 hsnd
                  exact ArithFunction.mUnpair2 hI0 hsnd)
  have htotal (L : M) : ∃ z : M, R L z := by
    obtain ⟨N, B, p, hLN, hp, hlen, href⟩ :=
      occurrence_reflection_local hACA c hc hNo T hT L
    refine ⟨mPair N (mPair B p), ?_⟩
    change Occurrence.LocalCertificate hACA c hc T L _ _ _
    rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    refine ⟨hLN, hp, hlen, ?_⟩
    apply (T.cylinderIncluded_iff hACA
      (Occurrence.reflectionTree hACA T (bitSet c) hc L N B) p).mpr
    intro w hw hpw
    exact (Occurrence.hasPath_reflectionTree_iff hACA T (bitSet c) hc L N B w).mpr
      ⟨hw, (Occurrence.wordReflection_iff c w L N B).mpr (href w hw hpw)⟩
  exact hR.exists_coded_choice hACA htotal

end BoundedHindman
