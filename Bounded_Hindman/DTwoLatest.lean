import Bounded_Hindman.ArithmeticClosure

namespace BoundedHindman.DTwoBounding

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

structure BoundedKeyApproximation (M : Type*) [ExpArith M]
    (S : Set (Set M)) (k : M) where
  key : M → M → M
  key_coded : IsCodedFun M S (fun p ↦ key (mUnpair1 p) (mUnpair2 p))
  injective_i : ∀ s i j, i < k → j < k → key i s = key j s → i = j
  mono_s : ∀ i, Monotone (key i)
  stable_i : ∀ i < k, ∃ T, ∀ t, T ≤ t → key i t = key i T
  unbounded : ∀ B, ∃ s i, i < k ∧ B < key i s
  key_bound : ∀ i < k, ∀ s, key i s ≤ (k + s) * (k + s + 1) + 2 * s
  cutoff : ∀ B, ∃ T, ∀ t, T ≤ t → ∀ i, i < k →
    (key i T ≤ B → key i t = key i T) ∧
    (B < key i T → B < key i t)

theorem pair_mono (hI0 : ModelsISigma 0 M S) {a b c d : M}
    (hac : a ≤ c) (hbd : b ≤ d) : mPair a b ≤ mPair c d := by
  have hsum : a + b ≤ c + d := add_le_add hac hbd
  have hprod := mul_le_mul hsum (add_le_add hsum (le_refl (1 : M)))
    (show 0 ≤ a + b + 1 from zero_le) (show 0 ≤ c + d from zero_le)
  have hform₁ := (mPair_eq_iff hI0).mp (rfl : mPair a b = mPair a b)
  have hform₂ := (mPair_eq_iff hI0).mp (rfl : mPair c d = mPair c d)
  have htwo : 2 * mPair a b ≤ 2 * mPair c d := by
    rw [← hform₁, ← hform₂]
    exact add_le_add hprod (mul_le_mul_of_nonneg_left hbd zero_le)
  by_contra h
  have hlt : mPair c d < mPair a b := not_le.mp h
  exact not_lt_of_ge htwo (mul_lt_mul_of_pos_left hlt ExpArith.two_pos)

def occursOrZeroFormula : L2Formula 2 1 :=
  .or (.eq (.var 1) .zero) (mPairMemFormula 0 (.var 1) (.var 0))

theorem isSigma0_occursOrZeroFormula : occursOrZeroFormula.IsSigma0 :=
  .or (.eq _ _) (isSigma0_mPairMemFormula _ _ _)

theorem holds_occursOrZeroFormula_iff (hI0 : ModelsISigma 0 M S)
    (c : M → M) (i x : M) :
    occursOrZeroFormula.Holds (Fin.snoc ![i] x) ![codedGraph c] ↔ x = 0 ∨ c x = i := by
  simp only [occursOrZeroFormula, L2Formula.holds_or, L2Formula.holds_eq,
    holds_mPairMemFormula_iff hI0, L2Term.eval_var, L2Term.eval_zero]
  change (x = 0 ∨ mPair x i ∈ codedGraph c) ↔ _
  rw [pair_mem_codedGraph_iff hI0]

theorem exists_latest (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i s : M) :
    ∃ l : M, l ≤ s ∧ (l = 0 ∨ c l = i) ∧ ∀ x ≤ s, c x = i → x ≤ l := by
  have hP : ∀ j : Fin 1, (![codedGraph c] : Fin 1 → Set M) j ∈ S := by
    intro j; fin_cases j; exact hc
  obtain ⟨l, hls, hl, hmax⟩ := exists_greatest_sigma0 hRCA.1.1
    occursOrZeroFormula isSigma0_occursOrZeroFormula ![i] ![codedGraph c] hP (s + 1)
    ⟨0, lt_of_le_of_lt zero_le (ExpArith.lt_add_one s),
      (holds_occursOrZeroFormula_iff hRCA.1.1 c i 0).mpr (Or.inl rfl)⟩
  refine ⟨l, ExpArith.lt_add_one_iff.mp hls,
    (holds_occursOrZeroFormula_iff hRCA.1.1 c i l).mp hl, ?_⟩
  intro x hxs hcx
  by_contra h
  exact hmax x (lt_of_le_of_lt hxs (ExpArith.lt_add_one s)) (not_le.mp h)
    ((holds_occursOrZeroFormula_iff hRCA.1.1 c i x).mpr (Or.inr hcx))

noncomputable def latest (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i s : M) : M :=
  (exists_latest hRCA c hc i s).choose

theorem latest_spec (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i s : M) :
    latest hRCA c hc i s ≤ s ∧
      (latest hRCA c hc i s = 0 ∨ c (latest hRCA c hc i s) = i) ∧
      ∀ x ≤ s, c x = i → x ≤ latest hRCA c hc i s :=
  (exists_latest hRCA c hc i s).choose_spec

theorem latest_eq_of_spec (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) {i s l : M}
    (hls : l ≤ s) (hl : l = 0 ∨ c l = i)
    (hmax : ∀ x ≤ s, c x = i → x ≤ l) : latest hRCA c hc i s = l := by
  obtain ⟨hb, hz, hm⟩ := latest_spec hRCA c hc i s
  apply le_antisymm
  · rcases hz with hz | hz
    · rw [hz]; exact zero_le
    · exact hmax _ hb hz
  · rcases hl with hl | hl
    · rw [hl]; exact zero_le
    · exact hm _ hls hl

theorem latest_mono (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i : M) : Monotone (latest hRCA c hc i) := by
  intro s t hst
  obtain ⟨hb, hz, _⟩ := latest_spec hRCA c hc i s
  rcases hz with hz | hz
  · rw [hz]; exact zero_le
  · exact (latest_spec hRCA c hc i t).2.2 _ (hb.trans hst) hz

theorem latest_stable (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i b : M) (hb : ∀ x, c x = i → x ≤ b) :
    ∀ t, b ≤ t → latest hRCA c hc i t = latest hRCA c hc i b := by
  intro t hbt
  apply le_antisymm
  · obtain ⟨_, hz, _⟩ := latest_spec hRCA c hc i t
    rcases hz with hz | hz
    · rw [hz]; exact zero_le
    · exact (latest_spec hRCA c hc i b).2.2 _ (hb _ hz) hz
  · exact latest_mono hRCA c hc i hbt

def latestGraphFormula : L2Formula 3 1 :=
  .and (.le (.var 2) (.var 1))
    (.and (.or (.eq (.var 2) .zero) (mPairMemFormula 0 (.var 2) (.var 0)))
      (.bdAllLe (.var 1) (.imp (mPairMemFormula 0 (.var 3) (.var 0))
        (.le (.var 3) (.var 2)))))

theorem isSigma0_latestGraphFormula : latestGraphFormula.IsSigma0 :=
  .and (.le _ _) (.and (.or (.eq _ _) (isSigma0_mPairMemFormula _ _ _))
    (.bdAllLe _ (.imp (isSigma0_mPairMemFormula _ _ _) (.le _ _))))

theorem holds_latestGraphFormula_iff (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (v : Fin 3 → M) :
    latestGraphFormula.Holds v ![codedGraph c] ↔ latest hRCA c hc (v 0) (v 1) = v 2 := by
  simp only [latestGraphFormula, L2Formula.holds_and, L2Formula.holds_le,
    L2Formula.holds_or, L2Formula.holds_eq, L2Formula.holds_bdAllLe,
    L2Formula.holds_imp, holds_mPairMemFormula_iff hRCA.1.1,
    L2Term.eval_var, L2Term.eval_zero]
  change (v 2 ≤ v 1 ∧ (v 2 = 0 ∨ mPair (v 2) (v 0) ∈ codedGraph c) ∧
    ∀ x ≤ v 1, mPair x (v 0) ∈ codedGraph c → x ≤ v 2) ↔ _
  simp only [pair_mem_codedGraph_iff hRCA.1.1]
  constructor
  · rintro ⟨hb, hz, hm⟩; exact latest_eq_of_spec hRCA c hc hb hz hm
  · intro heq
    simpa only [heq] using latest_spec hRCA c hc (v 0) (v 1)

noncomputable def latestKey (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i s : M) : M := mPair i (latest hRCA c hc i s)

def latestKeyGraphFormula : L2Formula 3 1 :=
  .bdExLe (.var 1) (.and
    (latestGraphFormula.renameVars ![0, 1, 3])
    (mPairEqFormula (.var 0) (.var 3) (.var 2)))

theorem isSigma0_latestKeyGraphFormula : latestKeyGraphFormula.IsSigma0 :=
  .bdExLe _ (.and (isSigma0_latestGraphFormula.renameVars _)
    (isSigma0_mPairEqFormula _ _ _))

theorem holds_latestKeyGraphFormula_iff (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (v : Fin 3 → M) :
    latestKeyGraphFormula.Holds v ![codedGraph c] ↔ latestKey hRCA c hc (v 0) (v 1) = v 2 := by
  simp only [latestKeyGraphFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    L2Formula.holds_renameVars, holds_mPairEqFormula_iff hRCA.1.1, L2Term.eval_var,
    holds_latestGraphFormula_iff hRCA c hc]
  change (∃ l ≤ v 1, latest hRCA c hc (v 0) (v 1) = l ∧ mPair (v 0) l = v 2) ↔ _
  exact ⟨fun ⟨l, _, hl, hp⟩ ↦ by simpa only [latestKey, hl] using hp,
    fun h ↦ ⟨latest hRCA c hc (v 0) (v 1),
      (latest_spec hRCA c hc (v 0) (v 1)).1, rfl, h⟩⟩

def pairedKeyGraphFormula : L2Formula 2 1 :=
  .bdExLe (.var 0) (.bdExLe (.var 0) (.and
    (mPairEqFormula (.var 2) (.var 3) (.var 0))
    (latestKeyGraphFormula.renameVars ![2, 3, 1])))

theorem isSigma0_pairedKeyGraphFormula : pairedKeyGraphFormula.IsSigma0 :=
  .bdExLe _ (.bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _)
    (isSigma0_latestKeyGraphFormula.renameVars _)))

theorem latestKey_isCodedFun (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) :
    IsCodedFun M S (fun p ↦ latestKey hRCA c hc (mUnpair1 p) (mUnpair2 p)) := by
  apply hRCA.1.isCodedFun_of_isSigma0 pairedKeyGraphFormula
    isSigma0_pairedKeyGraphFormula Fin.elim0 ![codedGraph c]
  · intro j; fin_cases j; exact hc
  · intro p z
    simp only [pairedKeyGraphFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
      L2Formula.holds_renameVars, holds_mPairEqFormula_iff hRCA.1.1, L2Term.eval_var,
      holds_latestKeyGraphFormula_iff hRCA c hc]
    change (∃ i ≤ p, ∃ s ≤ p, mPair i s = p ∧ latestKey hRCA c hc i s = z) ↔ _
    constructor
    · rintro ⟨i, _, s, _, hp, hz⟩
      simpa only [← hp, mUnpair1_mPair hRCA.1.1, mUnpair2_mPair hRCA.1.1] using hz
    · intro hz
      obtain ⟨i, s, hi, hs, hp⟩ := exists_mPair_eq hRCA.1.1 p
      refine ⟨i, hi, s, hs, hp, ?_⟩
      simpa only [← hp, mUnpair1_mPair hRCA.1.1, mUnpair2_mPair hRCA.1.1] using hz

theorem latestKey_mono (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (i : M) : Monotone (latestKey hRCA c hc i) :=
  fun _ _ hst ↦ pair_mono hRCA.1.1 le_rfl (latest_mono hRCA c hc i hst)

theorem latestKey_le_pair (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) {k i : M} (hi : i < k) (s : M) :
    latestKey hRCA c hc i s ≤ mPair k s :=
  pair_mono hRCA.1.1 hi.le (latest_spec hRCA c hc i s).1

theorem latestKey_cutoff (hRCA : ModelsRCA0 M S) (c : M → M)
    (hc : IsCodedFun M S c) (k B : M) :
    ∃ T, B ≤ T ∧ ∀ t, T ≤ t → ∀ i, i < k →
      (latestKey hRCA c hc i T ≤ B → latestKey hRCA c hc i t = latestKey hRCA c hc i T) ∧
      (B < latestKey hRCA c hc i T → B < latestKey hRCA c hc i t) := by
  let φ : L2Formula 3 1 := .and (.lt (.var 0) (.var 2))
    (mPairMemFormula 0 (.var 2) (.var 1))
  have hφ : φ.IsSigma0 := .and (.lt _ _) (isSigma0_mPairMemFormula _ _ _)
  have hP : ∀ j : Fin 1, (![codedGraph c] : Fin 1 → Set M) j ∈ S := by
    intro j; fin_cases j; exact hc
  have hev (i x : M) : φ.Holds (Fin.snoc (Fin.snoc ![B] i) x) ![codedGraph c] ↔
      B < x ∧ c x = i := by
    simp only [φ, L2Formula.holds_and, L2Formula.holds_lt,
      holds_mPairMemFormula_iff hRCA.1.1, L2Term.eval_var]
    change (B < x ∧ mPair x i ∈ codedGraph c) ↔ _
    rw [pair_mem_codedGraph_iff hRCA.1.1]
  obtain ⟨D, hD⟩ := exists_bounded_witnesses_of_sigma0_definition hRCA φ hφ ![B]
    ![codedGraph c] hP (fun i x ↦ B < x ∧ c x = i) hev k
  let T := max B D
  refine ⟨T, le_max_left _ _, fun t ht i hi ↦ ⟨?_, ?_⟩⟩
  · intro hlow
    have hno (x : M) (hx : T < x) : c x ≠ i := by
      intro hcx
      obtain ⟨z, hzD, hzB, hcz⟩ := hD i hi ⟨x, (le_max_left B D).trans_lt hx, hcx⟩
      have hzl : z ≤ latest hRCA c hc i T :=
        (latest_spec hRCA c hc i T).2.2 z (hzD.le.trans (le_max_right _ _)) hcz
      have hkey : latest hRCA c hc i T ≤ latestKey hRCA c hc i T :=
        le_mPair_right hRCA.1.1 _ _
      exact not_lt_of_ge (hzl.trans (hkey.trans hlow)) hzB
    have hl : latest hRCA c hc i t = latest hRCA c hc i T := by
      apply le_antisymm
      · obtain ⟨_, hz, _⟩ := latest_spec hRCA c hc i t
        rcases hz with hz | hz
        · rw [hz]; exact zero_le
        · have hb : latest hRCA c hc i t ≤ T :=
            le_of_not_gt fun hgt ↦ hno _ hgt hz
          exact (latest_spec hRCA c hc i T).2.2 _ hb hz
      · exact latest_mono hRCA c hc i ht
    exact congrArg (mPair i) hl
  · intro hhigh
    exact hhigh.trans_le (latestKey_mono hRCA c hc i ht)

noncomputable def boundedKeyApproximation (hRCA : ModelsRCA0 M S)
    (k : M) (c : M → M) (hc : IsCodedFun M S c)
    (hcolors : ∀ s, c s < k)
    (hfinite : ∀ i < k, ∃ b, ∀ x, c x = i → x ≤ b) :
    BoundedKeyApproximation M S k where
  key := latestKey hRCA c hc
  key_coded := latestKey_isCodedFun hRCA c hc
  injective_i := fun _ _ _ _ _ h ↦ (mPair_injective hRCA.1.1 h).1
  mono_s := latestKey_mono hRCA c hc
  stable_i := by
    intro i hi
    obtain ⟨b, hb⟩ := hfinite i hi
    exact ⟨b, fun t ht ↦ congrArg (mPair i) (latest_stable hRCA c hc i b hb t ht)⟩
  unbounded := by
    intro B
    refine ⟨B + 1, c (B + 1), hcolors _, ?_⟩
    have hl : B + 1 ≤ latest hRCA c hc (c (B + 1)) (B + 1) :=
      (latest_spec hRCA c hc _ _).2.2 _ le_rfl rfl
    exact (ExpArith.lt_add_one B).trans_le (hl.trans (le_mPair_right hRCA.1.1 _ _))
  key_bound := by
    intro i hi s
    have hp := latestKey_le_pair hRCA c hc hi s
    have hform := (mPair_eq_iff hRCA.1.1).mp (rfl : mPair k s = mPair k s)
    have hle : mPair k s ≤ 2 * mPair k s := by
      calc mPair k s ≤ mPair k s + mPair k s := le_self_add
           _ = 2 * mPair k s := by ring
    exact hp.trans (hform ▸ hle)
  cutoff := by
    intro B
    obtain ⟨T, _, hT⟩ := latestKey_cutoff hRCA c hc k B
    exact ⟨T, hT⟩

end BoundedHindman.DTwoBounding
