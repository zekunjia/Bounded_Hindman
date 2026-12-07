import Bounded_Hindman.SignedSource
import Bounded_Hindman.PiecewiseCollapse

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure MinimalSignedSourceSystem (hACA : ModelsACA0 M S) {r : M}
    (d : CodedWord M S r) (K : M) where
  tree : WordTree M S r K
  nonempty : tree.UnboundedLengths
  invariant : tree.ForwardInvariant hACA (SignedWords.positiveShift hACA.1.1.1)
  returns : tree.UniformCylinderReturns hACA (SignedWords.positiveShift hACA.1.1.1)
  dense : tree.DenseOrbits hACA (SignedWords.positiveShift hACA.1.1.1)
  coherent : ∀ z, tree.HasPath z → SignedCoherent z
  signed_invariant : ∀ z, tree.HasPath z → ∀ n m, tree.HasPath (SignedWords.shift hACA n m z)
  sources : ∀ z, tree.HasPath z →
    ((SignedWords.positiveShift hACA.1.1.1).orbitFamily hACA
      (SignedWords.extend hACA d)).CofinalLimit z
  nonsensitive : RegionalRelation.NotThickSensitive hACA tree

namespace Direct

noncomputable def evenWord (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    CodedWord M S (2 : M) :=
  CodedWord.ofBool hACA (fun x ↦ c (2 * x)) (even_mem hACA c hc)

theorem base_positive_sources (hACA : ModelsACA0 M S) (c : M → Bool) (hc : bitSet c ∈ S) :
    PositiveSources (base hACA c hc) (evenWord hACA c hc) := by
  intro f hf L B
  obtain ⟨z, hz, hrow⟩ := (base_hasPath_iff hACA c hc f).mp hf
  obtain ⟨b, hb, hsource⟩ := gamma_literal_sources hACA c hc hz L B
  refine ⟨b, hb, fun x _ hx ↦ ?_⟩
  apply value_eq_of_bool_eq
  simpa only [evenWord, CodedWord.toBool_ofBool, hrow] using (hsource x hx).1

theorem base_local_agreement (hACA : ModelsACA0 M S) (c : M → Bool)
    (hc : bitSet c ∈ S) (hNo : ¬ HasOrdinarySolution S c) :
    LocalSyndeticAgreement (base hACA c hc) := by
  intro L
  obtain ⟨p, R, D, hp, _, hD, _, hR, hsyn, hequal⟩ :=
    local_syndetic_agreement hACA c hc hNo L
  exact ⟨p, hp, D, hD, R, hR, hsyn,
    fun n hn u v hu hpu hv hpv x hx hxL ↦ hequal u v hu hpu hv hpv n hn x hx hxL⟩

theorem exists_signed_source_system (hACA : ModelsACA0 M S) (c : M → Bool)
    (hc : bitSet c ∈ S) (hNo : ¬ HasOrdinarySolution S c) :
    Nonempty (MinimalSignedSourceSystem hACA (evenWord hACA c hc) 1) := by
  obtain ⟨U, hU, hUi, hret, hdense, hcoh, htails, hsigned⟩ :=
    SignedWords.exists_minimal_signed_extension hACA binary_width (base hACA c hc)
      (base_unbounded hACA c hc) (base_invariant hACA c hc)
  exact ⟨{
    tree := U
    nonempty := hU
    invariant := hUi
    returns := hret
    dense := hdense
    coherent := hcoh
    signed_invariant := hsigned
    sources := fun z hz ↦ SignedWords.cofinal_sources_of_tails hACA (base hACA c hc)
      (evenWord hACA c hc) (base_positive_sources hACA c hc) (hcoh z hz) (htails z hz)
    nonsensitive := SignedWords.notThickSensitive_of_tails hACA (base hACA c hc) U
      hU hUi (base_dense hACA c hc) hcoh htails (base_local_agreement hACA c hc hNo)
  }⟩

end Direct

end BoundedHindman
