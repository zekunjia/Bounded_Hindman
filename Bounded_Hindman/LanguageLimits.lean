import Bounded_Hindman.TreeChoice
import Bounded_Hindman.BinaryWords

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace WordTree

theorem live_of_prefix (hACA : ModelsACA0 M S) {r K p q : M}
    (T : WordTree M S r K) (hp : IsCodedSeqM r K p) (hq : T.Live q)
    (hpq : IsSeqPrefixM K p q) : T.Live p := by
  obtain ⟨w, hw, hqw⟩ := T.exists_path_of_live hACA hq
  exact T.live_of_path hACA hp hw (fun i hi ↦
    (hpq.2 i hi).trans (hqw i (hi.trans_le hpq.1)))

end WordTree

namespace WordTreeFamily

noncomputable def languageFamily (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) : CodedWordFamily M S (2 : M) := by
  classical
  refine {
    word := fun a ↦ {
      val := fun p ↦ if (F a).Live p then 1 else 0
      coded := ?_
      bound := ?_ }
    arith := ?_ }
  · have hP := F.live_definable hACA.1.1.1
      (ArithFunction.const a) (ArithFunction.var (0 : Fin 1))
    exact (ArithFunction.ite hP (ArithFunction.const 1) (ArithFunction.const 0)).isCodedFun hACA
  · intro p
    split_ifs <;> norm_num
  · exact ArithFunction.ite
      (F.live_definable hACA.1.1.1 (ArithFunction.var (0 : Fin 2)) (ArithFunction.var 1))
      (ArithFunction.const 1) (ArithFunction.const 0)

theorem languageFamily_one_iff (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (a p : M) :
    F.languageFamily hACA a p = 1 ↔ (F a).Live p := by
  classical
  change (if (F a).Live p then (1 : M) else 0) = 1 ↔ (F a).Live p
  split_ifs <;> simp_all

def CofinalLanguages {r K : M} (F : WordTreeFamily M S r K) (A : Set M) : Prop :=
  ∀ Q B : M, ∃ a : M, B < a ∧ ∀ p < Q, ((F a).Live p ↔ p ∈ A)

theorem cofinalLanguages_of_limit (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (w : CodedWord M S (2 : M))
    (hw : (F.languageFamily hACA).CofinalLimit w) :
    F.CofinalLanguages (bitSet w.toBool) := by
  intro Q B
  obtain ⟨a, ha, hagree⟩ := hw Q B
  refine ⟨a, ha, fun p hp ↦ ?_⟩
  change (F a).Live p ↔ w.toBool p = true
  rw [w.toBool_true_iff, ← hagree p hp, F.languageFamily_one_iff hACA]

theorem exists_cofinal_languages (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) : ∃ A : Set M, A ∈ S ∧ F.CofinalLanguages A := by
  obtain ⟨w, hw⟩ := (F.languageFamily hACA).exists_cofinal_limit hACA (K := 1) (by simp)
  exact ⟨bitSet w.toBool, w.toBool_mem hACA, F.cofinalLanguages_of_limit hACA w hw⟩

end WordTreeFamily

namespace LanguageLimit

def nodeCodeBound (K n : M) : M :=
  (n + exp2 (K * n)) * (n + exp2 (K * n) + 1) + exp2 (K * n) + 1

theorem node_lt_codeBound (hI0 : ModelsISigma 0 M S) {r K n p : M}
    (hp : IsCodedSeqM r K p) (hn : mUnpair1 p ≤ n) : p < nodeCodeBound K n := by
  have hc : mUnpair2 p ≤ exp2 (K * n) := hp.1.le.trans
    (exp2_mono (mul_le_mul_of_nonneg_left hn zero_le))
  have hs : mUnpair1 p + mUnpair2 p ≤ n + exp2 (K * n) := add_le_add hn hc
  calc
    p = mPair (mUnpair1 p) (mUnpair2 p) := (mPair_mUnpair hI0 p).symm
    _ ≤ (mUnpair1 p + mUnpair2 p) * (mUnpair1 p + mUnpair2 p + 1) + mUnpair2 p :=
      add_le_add (divM_le hI0 ExpArith.two_pos) le_rfl
    _ ≤ (n + exp2 (K * n)) * (n + exp2 (K * n) + 1) + exp2 (K * n) :=
      add_le_add (mul_le_mul hs (add_le_add hs le_rfl) zero_le zero_le) hc
    _ < nodeCodeBound K n := ExpArith.lt_add_one _

theorem valid_of_mem (_hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) {A : Set M} (hcof : F.CofinalLanguages A)
    {p : M} (hp : p ∈ A) : IsCodedSeqM r K p := by
  obtain ⟨a, _, hmatch⟩ := hcof (p + 1) 0
  exact ((hmatch p (ExpArith.lt_add_one p)).mpr hp).1

theorem prefix_mem (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) {A : Set M} (hcof : F.CofinalLanguages A)
    {p q : M} (hp : IsCodedSeqM r K p) (hq : q ∈ A)
    (hpq : IsSeqPrefixM K p q) : p ∈ A := by
  obtain ⟨a, _, hmatch⟩ := hcof (max p q + 1) 0
  have hpB : p < max p q + 1 := (le_max_left _ _).trans_lt (ExpArith.lt_add_one _)
  have hqB : q < max p q + 1 := (le_max_right _ _).trans_lt (ExpArith.lt_add_one _)
  exact (hmatch p hpB).mp ((F a).live_of_prefix hACA hp ((hmatch q hqB).mpr hq) hpq)

def tree (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) : WordTree M S r K where
  nodes := A
  coded := hA
  valid := fun _ hp ↦ valid_of_mem hACA F hcof hp
  prefix_closed := fun _ _ hp hq hpq ↦ prefix_mem hACA F hcof hp hq hpq

theorem tree_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) (hU : ∀ a : M, (F a).UnboundedLengths) :
    (tree hACA F A hA hcof).UnboundedLengths := by
  intro n
  obtain ⟨a, _, hmatch⟩ := hcof (nodeCodeBound K n) 0
  obtain ⟨w, hw⟩ := (F a).hasPath_of_unbounded hACA (hU a)
  obtain ⟨c, hc, _⟩ := hw n
  have hp := hc.isCodedSeq hACA.1.1.1
  have hlen : mUnpair1 (mPair n c) = n := mUnpair1_mPair hACA.1.1.1 _ _
  have hbound := node_lt_codeBound hACA.1.1.1 hp hlen.le
  refine ⟨mPair n c, (hmatch _ hbound).mp ?_, hlen.ge⟩
  exact (F a).live_of_path hACA hp hw ((nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2)

theorem tree_live_iff (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) (p : M) :
    (tree hACA F A hA hcof).Live p ↔ p ∈ A := by
  constructor
  · exact (tree hACA F A hA hcof).mem_of_live hACA
  · intro hp
    have hpValid := valid_of_mem hACA F hcof hp
    refine ⟨hpValid, fun n ↦ ?_⟩
    let d := max n (mUnpair1 p)
    let Q := max (p + 1) (nodeCodeBound K d)
    obtain ⟨a, _, hmatch⟩ := hcof Q 0
    have hpQ : p < Q := (ExpArith.lt_add_one p).trans_le (le_max_left _ _)
    obtain ⟨w, hw, hpw⟩ := (F a).exists_path_of_live hACA ((hmatch p hpQ).mpr hp)
    obtain ⟨c, hc, _⟩ := hw d
    have hcValid := hc.isCodedSeq hACA.1.1.1
    have hlen : mUnpair1 (mPair d c) = d := mUnpair1_mPair hACA.1.1.1 _ _
    have hcQ : mPair d c < Q := (node_lt_codeBound hACA.1.1.1 hcValid hlen.le).trans_le
      (le_max_right _ _)
    have hcLive := (F a).live_of_path hACA hcValid hw
      ((nodeAgrees_pair_iff hACA.1.1.1 w).mpr hc.2)
    refine ⟨mPair d c, (hmatch _ hcQ).mp hcLive, ?_, fun i hip hiq ↦ ?_⟩
    · rw [hlen]
      exact le_max_left _ _
    · rw [mUnpair1_mPair hACA.1.1.1] at hiq
      rw [mUnpair2_mPair hACA.1.1.1]
      exact (hpw i hip).trans (hc.2 i hiq).symm

theorem finite_language_matching (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) (n B : M) :
    ∃ a : M, B < a ∧ ∀ p : M, IsCodedSeqM r K p → mUnpair1 p ≤ n →
      ((F a).Live p ↔ (tree hACA F A hA hcof).Live p) := by
  obtain ⟨a, ha, hmatch⟩ := hcof (nodeCodeBound K n) B
  refine ⟨a, ha, fun p hp hn ↦ ?_⟩
  exact (hmatch p (node_lt_codeBound hACA.1.1.1 hp hn)).trans
    (tree_live_iff hACA F A hA hcof p).symm

theorem path_inclusion (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) (T : WordTree M S r K)
    (hsub : ∀ a : M, ∀ w : CodedWord M S r, (F a).HasPath w → T.HasPath w)
    {w : CodedWord M S r} (hw : (tree hACA F A hA hcof).HasPath w) : T.HasPath w := by
  intro n
  obtain ⟨c, hc, hcA⟩ := hw n
  obtain ⟨a, _, hmatch⟩ := hcof (mPair n c + 1) 0
  have hpLive := (hmatch _ (ExpArith.lt_add_one _)).mpr hcA
  obtain ⟨v, hv, hpv⟩ := (F a).exists_path_of_live hACA hpLive
  exact ⟨c, hc, T.mem_of_hasPath hACA.1.1.1 (hsub a v hv) hpLive.1 hpv⟩

theorem coordinate_constraint (hACA : ModelsACA0 M S) {r K : M}
    (F : WordTreeFamily M S r K) (A : Set M) (hA : A ∈ S)
    (hcof : F.CofinalLanguages A) (j value : M)
    (hgood : ∀ p ∈ A, ∃ a : M, (F a).Live p ∧
      ∀ v : CodedWord M S r, (F a).HasPath v → v j = value)
    {w : CodedWord M S r} (hw : (tree hACA F A hA hcof).HasPath w) : w j = value := by
  obtain ⟨c, hc, hcA⟩ := hw (j + 1)
  obtain ⟨a, hp, ha⟩ := hgood _ hcA
  obtain ⟨v, hv, hpv⟩ := (F a).exists_path_of_live hACA hp
  have hpv' := (nodeAgrees_pair_iff hACA.1.1.1 v).mp hpv
  exact (hc.2 j (ExpArith.lt_add_one j)).symm.trans
    ((hpv' j (ExpArith.lt_add_one j)).trans (ha v hv))

end LanguageLimit

end BoundedHindman
