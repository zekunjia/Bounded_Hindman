import Bounded_Hindman.DirectSource
import Bounded_Hindman.ImageFamilies
import Bounded_Hindman.LanguageLimits

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

namespace PSSampling

def BlockStart (E : Set M) (R a e : M) : Prop :=
  a < e ∧ ∀ i : M, 0 < i → i ≤ a + 1 →
    ∃ h : M, 0 < h ∧ h ≤ R ∧ e + i + h ∈ E

theorem blockStart_arith {E : Set M} (hE : E ∈ S) (R : M) :
    ArithDefinable S (fun v : Fin 2 → M ↦ BlockStart E R (v 0) (v 1)) := by
  have hh : ArithDefinable S (fun v : Fin 4 → M ↦
      0 < v 3 ∧ v 3 ≤ R ∧ v 1 + v 2 + v 3 ∈ E) :=
    ((ArithFunction.const 0).lt (ArithFunction.var 3)).and
      (((ArithFunction.var 3).le (.const R)).and
        ((((ArithFunction.var 1).add (.var 2)).add (.var 3)).mem hE))
  have hi : ArithDefinable S (fun v : Fin 3 → M ↦
      0 < v 2 ∧ v 2 ≤ v 0 + 1) :=
    ((ArithFunction.const 0).lt (ArithFunction.var 2)).and
      ((ArithFunction.var 2).le ((ArithFunction.var 0).add (.const 1)))
  exact (((ArithFunction.var (0 : Fin 2)).lt (.var 1)).and
    (hi.imp hh.ex).all).congr (fun v ↦ by
      simp only [BlockStart, Fin.snoc]
      exact and_congr_right (fun _ ↦ forall_congr' (fun _ ↦ and_imp)))

theorem exists_block_starts (hACA : ModelsACA0 M S) {E : Set M}
    (hE : E ∈ S) {R : M} (hcover : ForwardCover E R) :
    ∃ e : M → M, IsCodedFun M S e ∧ ∀ a : M, BlockStart E R a (e a) := by
  apply ArithDefinable.exists_coded_choice
    (R := fun a e ↦ BlockStart E R a e) (blockStart_arith hE R) hACA
  intro a
  exact hcover (a + 1) (lt_of_le_of_lt zero_le (ExpArith.lt_add_one a)) a

noncomputable def markerFamily (hACA : ModelsACA0 M S) (E : Set M)
    (hE : E ∈ S) (e : M → M) (he : IsCodedFun M S e) :
    CodedWordFamily M S (2 : M) := by
  classical
  have hef := ArithFunction.of_isCodedFun hACA.1.1.1 he
  refine {
    word := fun a ↦ {
      val := fun n ↦ if 0 < n ∧ e a + n ∈ E then 1 else 0
      coded := ?_
      bound := ?_ }
    arith := ?_ }
  · have hP : ArithDefinable S (fun v : Fin 1 → M ↦ 0 < v 0 ∧ e a + v 0 ∈ E) :=
      ((ArithFunction.const 0).lt (ArithFunction.var 0)).and
        (((ArithFunction.const (e a)).add (.var 0)).mem hE)
    exact (ArithFunction.ite hP (.const 1) (.const 0)).isCodedFun hACA
  · intro n
    split_ifs <;> norm_num
  · have heval : ArithFunction S (fun v : Fin 2 → M ↦ e (v 0)) :=
      hef.reindex (fun _ ↦ 0)
    have hP : ArithDefinable S (fun v : Fin 2 → M ↦ 0 < v 1 ∧ e (v 0) + v 1 ∈ E) :=
      ((ArithFunction.const 0).lt (ArithFunction.var 1)).and
        ((heval.add (.var 1)).mem hE)
    exact ArithFunction.ite hP (.const 1) (.const 0)

theorem markerFamily_one_iff (hACA : ModelsACA0 M S) (E : Set M)
    (hE : E ∈ S) (e : M → M) (he : IsCodedFun M S e) (a n : M) :
    markerFamily hACA E hE e he a n = 1 ↔ 0 < n ∧ e a + n ∈ E := by
  classical
  change (if 0 < n ∧ e a + n ∈ E then (1 : M) else 0) = 1 ↔ _
  split_ifs <;> simp_all

theorem markerFamily_hits (hACA : ModelsACA0 M S) (E : Set M)
    (hE : E ∈ S) (e : M → M) (he : IsCodedFun M S e) {R a b : M}
    (hblock : BlockStart E R a (e a)) (hba : b ≤ a) :
    ∃ n : M, b < n ∧ n ≤ b + (R + 1) ∧ markerFamily hACA E hE e he a n = 1 := by
  obtain ⟨h, hh, hhR, hmem⟩ := hblock.2 (b + 1)
    (lt_of_le_of_lt zero_le (ExpArith.lt_add_one b)) (add_le_add hba le_rfl)
  refine ⟨b + 1 + h, (ExpArith.lt_add_one b).trans_le le_self_add, ?_,
    (markerFamily_one_iff hACA E hE e he a _).mpr ⟨?_, ?_⟩⟩
  · simpa only [add_assoc, add_comm 1 R] using
      (add_le_add le_rfl hhR : b + 1 + h ≤ b + 1 + R)
  · exact lt_of_le_of_lt zero_le ((ExpArith.lt_add_one b).trans_le le_self_add)
  · simpa only [add_assoc] using hmem

end PSSampling

noncomputable def sampleImageFamily (hACA : ModelsACA0 M S) {K : M}
    (V : WordTree M S (2 : M) K) (e : M → M) (he : IsCodedFun M S e) :
    WordTreeFamily M S (2 : M) K :=
  ((CodedReindexFamily.ofAction ReindexAction.oneSidedShift).imageFamily hACA
    (WordTreeFamily.const hACA V)).reindex hACA e he

theorem sampleImageFamily_hasPath_iff (hACA : ModelsACA0 M S) {K : M}
    (hK : (2 : M) ≤ exp2 K) (V : WordTree M S (2 : M) K)
    (e : M → M) (he : IsCodedFun M S e) (a : M) (v : CodedWord M S (2 : M)) :
    (sampleImageFamily hACA V e he a).HasPath v ↔
      ∃ w : CodedWord M S (2 : M), V.HasPath w ∧
        ReindexAction.oneSidedShift.act hACA (e a) w = v :=
  (ReindexAction.oneSidedShift.atTime (e a)).image_hasPath_iff hACA hK V v

namespace PSSampling

theorem pair_limit_left (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (F G : CodedWordFamily M S r) (z : CodedWord M S r)
    (hz : (F.pair hACA hr G).CofinalLimit z) : F.CofinalLimit (z.row hACA 0) := by
  intro n B
  obtain ⟨a, ha, hagree⟩ := hz (rowBound 0 n) B
  refine ⟨a, ha, ?_⟩
  simpa only [CodedWordFamily.pair, CodedWord.row_pair_zero] using
    CodedWord.row_agree hACA 0 hagree

theorem pair_limit_right (hACA : ModelsACA0 M S) {r : M} (hr : 0 < r)
    (F G : CodedWordFamily M S r) (z : CodedWord M S r)
    (hz : (F.pair hACA hr G).CofinalLimit z) : G.CofinalLimit (z.row hACA 1) := by
  intro n B
  obtain ⟨a, ha, hagree⟩ := hz (rowBound 1 n) B
  refine ⟨a, ha, ?_⟩
  simpa only [CodedWordFamily.pair, CodedWord.row_pair_one] using
    CodedWord.row_agree hACA 1 hagree

theorem pair_limit_two_ones (hACA : ModelsACA0 M S)
    (F G : CodedWordFamily M S (2 : M)) (z : CodedWord M S (2 : M))
    (hz : (F.pair hACA ExpArith.two_pos G).CofinalLimit z) {p n : M}
    (hp : z.row hACA 0 p = 1) (hn : z.row hACA 1 n = 1) (B : M) :
    ∃ a : M, B < a ∧ F a p = 1 ∧ G a n = 1 := by
  obtain ⟨a, ha, hagree⟩ := hz (max (mPair 0 p) (mPair 1 n) + 1) B
  have hzero := hagree (mPair 0 p)
    ((le_max_left _ _).trans_lt (ExpArith.lt_add_one _))
  have hone := hagree (mPair 1 n)
    ((le_max_right _ _).trans_lt (ExpArith.lt_add_one _))
  have hzero' : F a p = z.row hACA 0 p := by
    simpa only [CodedWordFamily.pair, CodedWord.pair_zero, CodedWord.row_apply] using hzero
  have hone' : G a n = z.row hACA 1 n := by
    simpa only [CodedWordFamily.pair, CodedWord.pair_one, CodedWord.row_apply] using hone
  exact ⟨a, ha, hzero'.trans hp, hone'.trans hn⟩

theorem marker_limit_positive (hACA : ModelsACA0 M S) (E : Set M)
    (hE : E ∈ S) (e : M → M) (he : IsCodedFun M S e)
    (d : CodedWord M S (2 : M))
    (hd : (markerFamily hACA E hE e he).CofinalLimit d) :
    ∀ n ∈ bitSet d.toBool, 0 < n := by
  intro n hn
  have hdn : d n = 1 := (d.toBool_true_iff n).mp hn
  obtain ⟨a, _, hagree⟩ := hd (n + 1) 0
  exact ((markerFamily_one_iff hACA E hE e he a n).mp
    ((hagree n (ExpArith.lt_add_one n)).trans hdn)).1

theorem marker_limit_syndetic (hACA : ModelsACA0 M S) (E : Set M)
    (hE : E ∈ S) (e : M → M) (he : IsCodedFun M S e) (R : M)
    (hblock : ∀ a : M, BlockStart E R a (e a))
    (d : CodedWord M S (2 : M))
    (hd : (markerFamily hACA E hE e he).CofinalLimit d) :
    ∀ b : M, ∃ n : M, b < n ∧ n ≤ b + (R + 1) ∧ n ∈ bitSet d.toBool := by
  intro b
  obtain ⟨a, ha, hagree⟩ := hd (b + (R + 1) + 1) b
  obtain ⟨n, hbn, hn, hmark⟩ := markerFamily_hits hACA E hE e he (hblock a) ha.le
  refine ⟨n, hbn, hn, (d.toBool_true_iff n).mpr ?_⟩
  exact (hagree n (hn.trans_lt (ExpArith.lt_add_one _))).symm.trans hmark

end PSSampling

structure PSSamplingData (hACA : ModelsACA0 M S) {K : M}
    (V : WordTree M S (2 : M) K) (E : Set M) (R L : M)
    (β : CodedWord M S (2 : M)) where
  blockStart : M → M
  blockStart_coded : IsCodedFun M S blockStart
  blockStart_spec : ∀ a : M, PSSampling.BlockStart E R a (blockStart a)
  language : Set M
  language_mem : language ∈ S
  language_cofinal : (sampleImageFamily hACA V blockStart blockStart_coded).CofinalLanguages language
  times : Set M
  times_mem : times ∈ S
  times_positive : ∀ n ∈ times, 0 < n
  times_syndetic : ∀ b : M, ∃ n : M, b < n ∧ n ≤ b + (R + 1) ∧ n ∈ times
  collapse : ∀ w : CodedWord M S (2 : M),
    (LanguageLimit.tree hACA (sampleImageFamily hACA V blockStart blockStart_coded)
      language language_mem language_cofinal).HasPath w →
    ∀ n ∈ times, ∀ x : M, 0 < x → x ≤ L → w (n + x) = β x

namespace PSSamplingData

variable {hACA : ModelsACA0 M S} {K : M} {V : WordTree M S (2 : M) K}
  {E : Set M} {R L : M} {β : CodedWord M S (2 : M)}

noncomputable def imageFamily (d : PSSamplingData hACA V E R L β) :
    WordTreeFamily M S (2 : M) K :=
  sampleImageFamily hACA V d.blockStart d.blockStart_coded

noncomputable def limitTree (d : PSSamplingData hACA V E R L β) :
    WordTree M S (2 : M) K :=
  LanguageLimit.tree hACA d.imageFamily d.language d.language_mem d.language_cofinal

end PSSamplingData

namespace PSSampling

theorem exists_data (hACA : ModelsACA0 M S) {K : M}
    (V : WordTree M S (2 : M) K) (E : Set M) (hE : E ∈ S) (R L : M)
    (hcover : ForwardCover E R) (β : CodedWord M S (2 : M))
    (hcollapse : ∀ w : CodedWord M S (2 : M), V.HasPath w →
      ∀ q ∈ E, ∀ x : M, 0 < x → x ≤ L → w (q + x) = β x) :
    Nonempty (PSSamplingData hACA V E R L β) := by
  obtain ⟨e, he, hblock⟩ := exists_block_starts hACA hE hcover
  let H := sampleImageFamily hACA V e he
  let F := H.languageFamily hACA
  let G := markerFamily hACA E hE e he
  obtain ⟨z, hz⟩ := (F.pair hACA ExpArith.two_pos G).exists_cofinal_limit hACA
    (K := 1) (by simp)
  let ℓ := z.row hACA 0
  let d := z.row hACA 1
  let A := bitSet ℓ.toBool
  let D := bitSet d.toBool
  have hA : A ∈ S := ℓ.toBool_mem hACA
  have hD : D ∈ S := d.toBool_mem hACA
  have hleft : F.CofinalLimit ℓ := pair_limit_left hACA ExpArith.two_pos F G z hz
  have hright : G.CofinalLimit d := pair_limit_right hACA ExpArith.two_pos F G z hz
  have hcof : H.CofinalLanguages A := H.cofinalLanguages_of_limit hACA ℓ hleft
  refine ⟨{
    blockStart := e
    blockStart_coded := he
    blockStart_spec := hblock
    language := A
    language_mem := hA
    language_cofinal := hcof
    times := D
    times_mem := hD
    times_positive := marker_limit_positive hACA E hE e he d hright
    times_syndetic := marker_limit_syndetic hACA E hE e he R hblock d hright
    collapse := ?_ }⟩
  intro w hw n hn x hx hxL
  have hdn : z.row hACA 1 n = 1 := (d.toBool_true_iff n).mp hn
  apply LanguageLimit.coordinate_constraint hACA H A hA hcof (n + x) (β x) ?_ hw
  intro p hp
  have hlp : z.row hACA 0 p = 1 := (ℓ.toBool_true_iff p).mp hp
  obtain ⟨a, _, hFa, hGa⟩ := pair_limit_two_ones hACA F G z hz hlp hdn 0
  have hlive : (H a).Live p := (H.languageFamily_one_iff hACA a p).mp hFa
  have hsource : e a + n ∈ E := ((markerFamily_one_iff hACA E hE e he a n).mp hGa).2
  refine ⟨a, hlive, fun v hv ↦ ?_⟩
  obtain ⟨u, hu, huv⟩ := (ReindexAction.oneSidedShift.atTime (e a)).exists_preimage_of_image_hasPath
    hACA V hv
  have hvalue := congrArg (fun t : CodedWord M S (2 : M) ↦ t (n + x)) huv
  change u (e a + (n + x)) = v (n + x) at hvalue
  exact hvalue.symm.trans (by simpa only [add_assoc] using hcollapse u hu (e a + n) hsource x hx hxL)

end PSSampling

end BoundedHindman
