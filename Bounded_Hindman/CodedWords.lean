import Bounded_Hindman.ModelPrinciples
import Bounded_Hindman.ArithDefinability

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure CodedWord (M : Type*) [ExpArith M] (S : Set (Set M)) (r : M) where
  val : M → M
  coded : IsCodedFun M S val
  bound : ∀ i : M, val i < r

instance {r : M} : CoeFun (CodedWord M S r) (fun _ ↦ M → M) := ⟨CodedWord.val⟩

def WordPrefix {r : M} (K : M) (w : CodedWord M S r) (n c : M) : Prop :=
  c < exp2 (K * n) ∧ ∀ i < n, seqAt K c i = w i

theorem exists_wordPrefix (hRCA : ModelsRCA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (w : CodedWord M S r) (n : M) :
    ∃ c : M, WordPrefix K w n c := by
  let φ : L2Formula 2 1 := mPairMemFormula 0 (.var 0) (.var 1)
  have hφ : φ.IsSigma0 := isSigma0_mPairMemFormula _ _ _
  have hev (i v : M) :
      φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 i) v) ![codedGraph w.val] ↔ w i = v := by
    rw [holds_mPairMemFormula_iff hRCA.1.1]
    exact pair_mem_codedGraph_iff hRCA.1.1 w.val i v
  obtain ⟨c, hc, hw⟩ := exists_seq_code_of_isigma0 hRCA.1.1 φ hφ
    Fin.elim0 ![codedGraph w.val] (fun j ↦ by fin_cases j; exact w.coded) K n
    (fun i _ ↦ ⟨w i, (w.bound i).trans_le hr, (hev i (w i)).mpr rfl⟩)
  exact ⟨c, hc, fun i hi ↦ ((hev i _).mp (hw i hi)).symm⟩

theorem WordPrefix.isCodedSeq (hI0 : ModelsISigma 0 M S) {r K n c : M}
    {w : CodedWord M S r} (h : WordPrefix K w n c) :
    IsCodedSeqM r K (mPair n c) := by
  rw [isCodedSeqM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact ⟨h.1, fun i hi ↦ (h.2 i hi).symm ▸ w.bound i⟩

def WordAgree {r : M} (w v : CodedWord M S r) (n : M) : Prop :=
  ∀ i < n, w i = v i

theorem WordAgree.refl {r : M} (w : CodedWord M S r) (n : M) : WordAgree w w n :=
  fun _ _ ↦ rfl

theorem WordAgree.symm {r n : M} {w v : CodedWord M S r}
    (h : WordAgree w v n) : WordAgree v w n := fun i hi ↦ (h i hi).symm

theorem WordAgree.trans {r n : M} {u v w : CodedWord M S r}
    (h : WordAgree u v n) (h' : WordAgree v w n) : WordAgree u w n :=
  fun i hi ↦ (h i hi).trans (h' i hi)

theorem WordAgree.mono {r n m : M} {u v : CodedWord M S r}
    (h : WordAgree u v n) (hm : m ≤ n) : WordAgree u v m :=
  fun i hi ↦ h i (hi.trans_le hm)

def NodeAgrees {r : M} (K p : M) (w : CodedWord M S r) : Prop :=
  ∀ i < mUnpair1 p, seqAt K (mUnpair2 p) i = w i

theorem nodeAgrees_pair_iff (hI0 : ModelsISigma 0 M S) {r K n c : M}
    (w : CodedWord M S r) :
    NodeAgrees K (mPair n c) w ↔ ∀ i < n, seqAt K c i = w i := by
  simp only [NodeAgrees, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

structure WordTree (M : Type*) [ExpArith M] (S : Set (Set M)) (r K : M) where
  nodes : Set M
  coded : nodes ∈ S
  valid : ∀ p ∈ nodes, IsCodedSeqM r K p
  prefix_closed : ∀ p q : M, IsCodedSeqM r K p → q ∈ nodes →
    IsSeqPrefixM K p q → p ∈ nodes

def WordTree.HasPath {r K : M} (T : WordTree M S r K) (w : CodedWord M S r) : Prop :=
  ∀ n : M, ∃ c : M, WordPrefix K w n c ∧ mPair n c ∈ T.nodes

def WordTree.UnboundedLengths {r K : M} (T : WordTree M S r K) : Prop :=
  ∀ n : M, ∃ p ∈ T.nodes, n ≤ mUnpair1 p

theorem WordTree.hasPath_of_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) (hT : T.UnboundedLengths) :
    ∃ w : CodedWord M S r, T.HasPath w := by
  obtain ⟨g, hg, hgr, hpath⟩ := hACA.exists_infinite_branch_of_finBranchTree
    (r := r) (K := K) (T := T.nodes) ⟨T.coded, T.valid, T.prefix_closed, hT⟩
  exact ⟨⟨g, hg, hgr⟩, fun n ↦ by
    obtain ⟨c, hc, hcg, hcT⟩ := hpath n
    exact ⟨c, ⟨hc, hcg⟩, hcT⟩⟩

theorem WordTree.unbounded_of_hasPath (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) {w : CodedWord M S r} (hw : T.HasPath w) :
    T.UnboundedLengths := by
  intro n
  obtain ⟨c, _, hcT⟩ := hw n
  exact ⟨mPair n c, hcT, by rw [mUnpair1_mPair hI0]⟩

theorem WordTree.hasPath_iff_unbounded (hACA : ModelsACA0 M S) {r K : M}
    (T : WordTree M S r K) :
    (∃ w : CodedWord M S r, T.HasPath w) ↔ T.UnboundedLengths :=
  ⟨fun ⟨_, hw⟩ ↦ T.unbounded_of_hasPath hACA.1.1.1 hw,
    T.hasPath_of_unbounded hACA⟩

theorem WordTree.mem_of_hasPath (hI0 : ModelsISigma 0 M S) {r K : M}
    (T : WordTree M S r K) {w : CodedWord M S r} (hw : T.HasPath w)
    {p : M} (hp : IsCodedSeqM r K p) (hmatch : NodeAgrees K p w) : p ∈ T.nodes := by
  obtain ⟨c, hc, hcT⟩ := hw (mUnpair1 p)
  apply T.prefix_closed p (mPair (mUnpair1 p) c) hp hcT
  rw [isSeqPrefixM_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact ⟨le_rfl, fun i hi ↦ (hmatch i hi).trans (hc.2 i hi).symm⟩

theorem WordTree.hasPath_iff_all_prefixes (hRCA : ModelsRCA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K) (w : CodedWord M S r) :
    T.HasPath w ↔ ∀ p : M, IsCodedSeqM r K p → NodeAgrees K p w → p ∈ T.nodes := by
  constructor
  · exact fun hw _ hp hm ↦ T.mem_of_hasPath hRCA.1.1 hw hp hm
  · intro h n
    obtain ⟨c, hc⟩ := exists_wordPrefix hRCA hr w n
    exact ⟨c, hc, h (mPair n c) (hc.isCodedSeq hRCA.1.1)
      ((nodeAgrees_pair_iff hRCA.1.1 w).mpr hc.2)⟩

end BoundedHindman
