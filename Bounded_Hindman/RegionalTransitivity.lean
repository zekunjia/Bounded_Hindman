import Bounded_Hindman.RegionalProximal
import Bounded_Hindman.ProximalDiagonal
import Bounded_Hindman.Minimalization

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace CodedReindexMap

theorem comp_semiconjugates (P Q : CodedReindexMap M S) {A B C : ReindexAction M S}
    (hP : P.Semiconjugates B C) (hQ : Q.Semiconjugates A B) :
    (P.comp Q).Semiconjugates A C := by
  intro n i
  exact (hQ n (P.idx i)).trans (congrArg Q.idx (hP n i))

theorem selectRows_semiconjugates (hI0 : ModelsISigma 0 M S)
    (P Q : CodedReindexMap M S) {A B C : ReindexAction M S}
    (hP : P.Semiconjugates A B) (hQ : Q.Semiconjugates A C)
    (hfix : ∀ n p : M, mUnpair1 p ≠ 0 → mUnpair1 p ≠ 1 → A.idx n p = p) :
    (selectRows hI0 P Q).Semiconjugates A (ReindexAction.rowProduct hI0 B C) := by
  intro n p
  by_cases h0 : mUnpair1 p = 0
  · simp only [selectRows, ReindexAction.rowProduct, ite_eq_left h0,
      mUnpair1_mPair hI0, mUnpair2_mPair hI0, ite_true]
    exact hP n (mUnpair2 p)
  · by_cases h1 : mUnpair1 p = 1
    · simp only [selectRows, ReindexAction.rowProduct, ite_eq_right h0, ite_eq_left h1,
        mUnpair1_mPair hI0, mUnpair2_mPair hI0, one_ne_zero, ite_false, ite_true]
      exact hQ n (mUnpair2 p)
    · simpa only [selectRows, ReindexAction.rowProduct, ite_eq_right h0, ite_eq_right h1]
        using hfix n p h0 h1

theorem tripleFirstThird_semiconjugates (hI0 : ModelsISigma 0 M S)
    (A B C : ReindexAction M S) :
    (tripleFirstThird hI0).Semiconjugates
      (ReindexAction.rowProduct hI0 (ReindexAction.rowProduct hI0 A B) C)
      (ReindexAction.rowProduct hI0 A C) :=
  selectRows_semiconjugates hI0 _ _
    (comp_semiconjugates _ _ (row_zero_semiconjugates hI0 A B)
      (row_zero_semiconjugates hI0 (ReindexAction.rowProduct hI0 A B) C))
    (row_one_semiconjugates hI0 (ReindexAction.rowProduct hI0 A B) C)
    (ReindexAction.rowProduct_idx_unused hI0 (ReindexAction.rowProduct hI0 A B) C)

theorem tripleSecondThird_semiconjugates (hI0 : ModelsISigma 0 M S)
    (A B C : ReindexAction M S) :
    (tripleSecondThird hI0).Semiconjugates
      (ReindexAction.rowProduct hI0 (ReindexAction.rowProduct hI0 A B) C)
      (ReindexAction.rowProduct hI0 B C) :=
  selectRows_semiconjugates hI0 _ _
    (comp_semiconjugates _ _ (row_one_semiconjugates hI0 A B)
      (row_zero_semiconjugates hI0 (ReindexAction.rowProduct hI0 A B) C))
    (row_one_semiconjugates hI0 (ReindexAction.rowProduct hI0 A B) C)
    (ReindexAction.rowProduct_idx_unused hI0 (ReindexAction.rowProduct hI0 A B) C)

end CodedReindexMap

namespace CodedWordFamily

theorem hasPath_of_mapped_cofinalLimit (hACA : ModelsACA0 M S) {r K : M}
    (F : CodedWordFamily M S r) (P : CodedReindexMap M S) (T : WordTree M S r K)
    {w : CodedWord M S r} (hw : F.CofinalLimit w)
    (hF : ∀ n : M, T.HasPath (P.act hACA (F n))) : T.HasPath (P.act hACA w) := by
  intro L
  obtain ⟨a, _, hagree⟩ := hw (P.bound L) 0
  have hmap := P.act_agree hACA hagree
  obtain ⟨c, hc, hcT⟩ := hF a L
  exact ⟨c, ⟨hc.1, fun i hi ↦ (hc.2 i hi).trans (hmap i hi)⟩, hcT⟩

end CodedWordFamily

namespace ReindexAction

theorem rowTriple_act (hACA : ModelsACA0 M S) {r : M} (hr0 : 0 < r)
    (A B C : ReindexAction M S) (n : M) (x y z : CodedWord M S r) :
    (rowProduct hACA.1.1.1 (rowProduct hACA.1.1.1 A B) C).act hACA n
      (CodedWord.triple hACA hr0 x y z) =
      CodedWord.triple hACA hr0 (A.act hACA n x) (B.act hACA n y) (C.act hACA n z) := by
  change (rowProduct hACA.1.1.1 (rowProduct hACA.1.1.1 A B) C).act hACA n
      (CodedWord.pair hACA hr0 (CodedWord.pair hACA hr0 x y) z) = _
  rw [rowProduct_act, rowProduct_act]
  rfl

end ReindexAction

namespace RegionalRelation

theorem Related.trans_of_proximal (hACA : ModelsACA0 M S) {r K : M}
    (hr0 : 0 < r) (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ a b : M,
      T.HasPath (SignedWords.shift hACA a b w))
    (hQP : ∀ x y : CodedWord M S r, Related hACA T x y → PositiveProximal hACA x y)
    {x y z : CodedWord M S r} (hxy : Related hACA T x y) (hyz : Related hACA T y z) :
    Related hACA T x z := by
  let A := SignedWords.positiveShift hACA.1.1.1
  let A₂ := ReindexAction.rowProduct hACA.1.1.1 A A
  let A₃ := ReindexAction.rowProduct hACA.1.1.1 A₂ A
  let initial := CodedWord.triple hACA hr0 x y z
  let F := A₃.orbitFamily hACA initial
  let Ω := F.cofinalTree hACA (K := K)
  have hΩ : Ω.UnboundedLengths := F.cofinalTree_unbounded hACA hr
  have hΩInv : Ω.ForwardInvariant hACA A₃ := A₃.orbit_cofinal_invariant hACA hr initial
  obtain ⟨U, hU, hUinc, hUInv, hURet, _⟩ := A₃.exists_minimal_subsystem hACA hr Ω hΩ hΩInv
  have hlim (w : CodedWord M S r) (hw : U.HasPath w) : F.CofinalLimit w :=
    (F.cofinalTree_hasPath_iff hACA hr w).mp (hUinc w hw)
  have horbit (n : M) : F n = CodedWord.triple hACA hr0 (A.act hACA n x)
      (A.act hACA n y) (A.act hACA n z) :=
    ReindexAction.rowTriple_act hACA hr0 A A A n x y z
  have hTInv : T.ForwardInvariant hACA A := by
    intro w hw n
    change T.HasPath ((SignedWords.positiveShift hACA.1.1.1).act hACA n w)
    rw [positive_eq_shift]
    exact hInv w hw n 0
  let T₃ := (T.product hACA T).product hACA T
  have hInit : T₃.HasPath initial :=
    (WordTree.triple_hasPath_iff hACA hr0 hr T T T x y z).mpr
      ⟨(hxy.paths hACA).1, (hxy.paths hACA).2, (hyz.paths hACA).2⟩
  have hT₃Inv : T₃.ForwardInvariant hACA A₃ :=
    WordTree.product_forwardInvariant hACA hr (T.product hACA T) T A₂ A
      (T.product_forwardInvariant hACA hr T A A hTInv hTInv) hTInv
  have hUT₃ (w : CodedWord M S r) (hw : U.HasPath w) : T₃.HasPath w :=
    F.hasPath_of_cofinalLimit T₃ (hlim w hw) (fun n ↦ hT₃Inv initial hInit n)
  let P₀₁ := CodedReindexMap.row hACA.1.1.1 0
  let P₁₂ := CodedReindexMap.tripleSecondThird hACA.1.1.1
  let R := tree hACA T
  have hOrbitQ₀₁ (n : M) : R.HasPath (P₀₁.act hACA (F n)) := by
    rw [horbit]
    change R.HasPath (CodedWord.row hACA 0
      (CodedWord.triple hACA hr0 (A.act hACA n x) (A.act hACA n y) (A.act hACA n z)))
    rw [CodedWord.triple, CodedWord.row_pair_zero]
    apply (related_iff_tree_path hACA hr0 hr T _ _).mp
    simpa only [A, positive_eq_shift] using hxy.shift hACA hInv n 0
  have hOrbitQ₁₂ (n : M) : R.HasPath (P₁₂.act hACA (F n)) := by
    rw [horbit]
    change R.HasPath ((CodedReindexMap.tripleSecondThird hACA.1.1.1).act hACA
      (CodedWord.triple hACA hr0 (A.act hACA n x) (A.act hACA n y) (A.act hACA n z)))
    rw [CodedReindexMap.tripleSecondThird_act]
    apply (related_iff_tree_path hACA hr0 hr T _ _).mp
    simpa only [A, positive_eq_shift] using hyz.shift hACA hInv n 0
  have hUQ₀₁ (w : CodedWord M S r) (hw : U.HasPath w) : R.HasPath (P₀₁.act hACA w) :=
    F.hasPath_of_mapped_cofinalLimit hACA P₀₁ R (hlim w hw) hOrbitQ₀₁
  have hUQ₁₂ (w : CodedWord M S r) (hw : U.HasPath w) : R.HasPath (P₁₂.act hACA w) :=
    F.hasPath_of_mapped_cofinalLimit hACA P₁₂ R (hlim w hw) hOrbitQ₁₂
  have hcomm₀₁ : P₀₁.Semiconjugates A₃ A₂ := CodedReindexMap.row_zero_semiconjugates hACA.1.1.1 A₂ A
  have hcomm₁₂ : P₁₂.Semiconjugates A₃ A₂ :=
    CodedReindexMap.tripleSecondThird_semiconjugates hACA.1.1.1 A A A
  have hdiag (P : CodedReindexMap M S) (hcomm : P.Semiconjugates A₃ A₂)
      (hR : ∀ w : CodedWord M S r, U.HasPath w → R.HasPath (P.act hACA w))
      (w : CodedWord M S r) (hw : U.HasPath w) :
      (P.act hACA w).row hACA 0 = (P.act hACA w).row hACA 1 := by
    have hIInv := P.image_forwardInvariant hACA hr U hcomm hUInv
    have hIRet := P.image_uniform_returns hACA U hcomm hURet
    have hprox (v : CodedWord M S r) (hv : (P.imageTree hACA U).HasPath v) :
        PositiveProximal hACA (v.row hACA 0) (v.row hACA 1) := by
      obtain ⟨w', hw', rfl⟩ := P.exists_preimage_of_image_hasPath hACA U hv
      exact hQP _ _ ((tree_hasPath_iff hACA T _).mp (hR w' hw')).2
    exact pair_tree_diagonal hACA (P.imageTree hACA U) hIInv hIRet hprox
      (P.act hACA w) (P.image_hasPath_of_map hACA hr U hw)
  obtain ⟨w, hw⟩ := U.hasPath_of_unbounded hACA hU
  obtain ⟨uv, z', huv, hz', hwpair⟩ :=
    (WordTree.product_hasPath_iff_exists_pair hACA hr0 hr (T.product hACA T) T w).mp (hUT₃ w hw)
  obtain ⟨x', y', _, _, huvpair⟩ :=
    (WordTree.product_hasPath_iff_exists_pair hACA hr0 hr T T uv).mp huv
  have hwtriple : CodedWord.triple hACA hr0 x' y' z' = w := by
    change CodedWord.pair hACA hr0 (CodedWord.pair hACA hr0 x' y') z' = w
    rw [huvpair]
    exact hwpair
  have h01 : x' = y' := by
    have h := hdiag P₀₁ hcomm₀₁ hUQ₀₁ w hw
    rw [← hwtriple] at h
    change CodedWord.row hACA 0 (CodedWord.row hACA 0 (CodedWord.triple hACA hr0 x' y' z')) =
      CodedWord.row hACA 1 (CodedWord.row hACA 0 (CodedWord.triple hACA hr0 x' y' z')) at h
    simpa only [CodedWord.triple_first, CodedWord.triple_second] using h
  have h12 : y' = z' := by
    have h := hdiag P₁₂ hcomm₁₂ hUQ₁₂ w hw
    rw [← hwtriple] at h
    change CodedWord.row hACA 0 ((CodedReindexMap.tripleSecondThird hACA.1.1.1).act hACA
      (CodedWord.triple hACA hr0 x' y' z')) =
      CodedWord.row hACA 1 ((CodedReindexMap.tripleSecondThird hACA.1.1.1).act hACA
        (CodedWord.triple hACA hr0 x' y' z')) at h
    simpa only [CodedReindexMap.tripleSecondThird_act, CodedWord.row_pair_zero,
      CodedWord.row_pair_one] using h
  have hproxXZ : PositiveProximal hACA x z := by
    intro s B
    let P := CodedReindexMap.tripleFirstThird hACA.1.1.1
    let L := rowBound 0 s + rowBound 1 s
    obtain ⟨n, hn, hnear⟩ := hlim w hw (P.bound L) B
    have hmap := P.act_agree hACA hnear
    rw [horbit, ← hwtriple] at hmap
    change WordAgree ((CodedReindexMap.tripleFirstThird hACA.1.1.1).act hACA
      (CodedWord.triple hACA hr0 (A.act hACA n x) (A.act hACA n y) (A.act hACA n z)))
      ((CodedReindexMap.tripleFirstThird hACA.1.1.1).act hACA (CodedWord.triple hACA hr0 x' y' z')) L at hmap
    rw [CodedReindexMap.tripleFirstThird_act, CodedReindexMap.tripleFirstThird_act] at hmap
    have h0 := CodedWord.row_agree hACA 0 (hmap.mono (show rowBound 0 s ≤ L from le_self_add))
    have h1 := CodedWord.row_agree hACA 1 (hmap.mono (show rowBound 1 s ≤ L from le_add_self))
    rw [CodedWord.row_pair_zero, CodedWord.row_pair_zero] at h0
    rw [CodedWord.row_pair_one, CodedWord.row_pair_one, ← h12, ← h01] at h1
    exact ⟨n, hn, h0.trans h1.symm⟩
  exact hproxXZ.related hACA (hxy.paths hACA).1 (hyz.paths hACA).2

theorem Related.trans (hACA : ModelsACA0 M S) {r K : M}
    (hr : r ≤ exp2 K) (T : WordTree M S r K)
    (hInv : ∀ w : CodedWord M S r, T.HasPath w → ∀ a b : M,
      T.HasPath (SignedWords.shift hACA a b w))
    (hCoherent : ∀ w : CodedWord M S r, T.HasPath w → SignedCoherent w)
    (hReturns : T.UniformCylinderReturns hACA (SignedWords.positiveShift hACA.1.1.1))
    (hNotThick : NotThickSensitive hACA T)
    {x y z : CodedWord M S r} (hxy : Related hACA T x y) (hyz : Related hACA T y z) :
    Related hACA T x z :=
  hxy.trans_of_proximal hACA (lt_of_le_of_lt zero_le (x.bound 0)) hr T hInv
    (fun _ _ h ↦ h.positiveProximal hACA hr T hInv hCoherent hReturns hNotThick) hyz

end RegionalRelation

end BoundedHindman
