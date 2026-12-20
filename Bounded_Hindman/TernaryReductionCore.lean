import PaperLib.Logic.ReverseMathematics.SecondOrderModel

namespace BoundedHindman

variable {M : Type*} [ExpArith M]

def Unbounded (H : Set M) : Prop := ∀ b : M, ∃ x ∈ H, b < x

def Homogeneous {α : Type*} (c : M → α) (H : Set M) (e : α) : Prop :=
  (∀ x ∈ H, 0 < x) ∧
  (∀ x ∈ H, c x = e) ∧
  (∀ x ∈ H, ∀ y ∈ H, x < y → c (x + y) = e)

def Stable (f : M → M → Bool) : Prop :=
  ∀ a : M, ∃ e : Bool, ∃ s : M, ∀ t : M, s ≤ t → f a t = e

structure TernaryReductionData (M : Type*) [ExpArith M] where
  lo : M → M
  hi : M → M
  phase : M → Bool
  hi_mono : Monotone hi
  hi_cofinal : ∀ b : M, ∃ B : M, ∀ x : M, B < x → b < hi x
  lo_le_hi : ∀ {x : M}, 0 < x → lo x ≤ hi x
  same_lo_add : ∀ {x y : M}, 0 < x → 0 < y →
    lo x = lo y → phase x = phase y →
    lo (x + y) = lo y ∧ phase (x + y) = !(phase y)
  add_low_of_lt : ∀ {x y : M}, 0 < x → 0 < y → lo x < lo y →
    lo (x + y) = lo x ∧ phase (x + y) = phase x
  hi_add_cases : ∀ {x y : M}, 0 < x → 0 < y → hi x < hi y →
    hi (x + y) = hi y ∨ hi (x + y) = hi y + 1

def color (A : TernaryReductionData M) (f : M → M → Bool) (x : M) : Bool :=
  Bool.xor (f (A.lo x) (A.hi x)) (A.phase x)

private theorem xor_eq_iff (a p e : Bool) :
    Bool.xor a p = e ↔ a = Bool.xor e p := by
  cases a <;> cases p <;> cases e <;> decide

private theorem xor_not_ne (e p : Bool) :
    Bool.xor e (!p) ≠ Bool.xor e p := by
  cases e <;> cases p <;> decide

theorem exists_unbounded_phase_image (H : Set M) (q : M → M) (p : M → Bool)
    (hU : ∀ b : M, ∃ x ∈ H, b < q x) :
    ∃ d : Bool, ∀ b : M, ∃ x ∈ H, p x = d ∧ b < q x := by
  classical
  by_cases hfalse : ∀ b : M, ∃ x ∈ H, p x = false ∧ b < q x
  · exact ⟨false, hfalse⟩
  · obtain ⟨b, hb⟩ := not_forall.mp hfalse
    refine ⟨true, fun a ↦ ?_⟩
    obtain ⟨x, hx, hxa⟩ := hU (max a b)
    have hbq : b < q x := lt_of_le_of_lt (le_max_right a b) hxa
    have hpx : p x = true := by
      cases hpx : p x with
      | false => exact False.elim (hb ⟨x, hx, hpx, hbq⟩)
      | true => rfl
    exact ⟨x, hx, hpx, lt_of_le_of_lt (le_max_left a b) hxa⟩

private theorem lt_of_hi_lt (A : TernaryReductionData M) {x y : M}
    (h : A.hi x < A.hi y) : x < y := by
  by_contra hn
  exact not_le_of_gt h (A.hi_mono (not_lt.mp hn))

theorem anchor_forces_change (A : TernaryReductionData M)
    (f : M → M → Bool) {H : Set M} {e : Bool}
    (hH : Homogeneous (color A f) H e) {x y : M}
    (hx : x ∈ H) (hy : y ∈ H)
    (hlo : A.lo x = A.lo y) (hphase : A.phase x = A.phase y)
    (hhi : A.hi x < A.hi y) :
    A.hi (x + y) = A.hi y + 1 ∧
      f (A.lo y) (A.hi y + 1) ≠ f (A.lo y) (A.hi y) := by
  obtain ⟨hslo, hsphase⟩ := A.same_lo_add (hH.1 x hx) (hH.1 y hy) hlo hphase
  have hsum := hH.2.2 x hx y hy (lt_of_hi_lt A hhi)
  have hyc := hH.2.1 y hy
  have hsumf : f (A.lo y) (A.hi (x + y)) = Bool.xor e (!(A.phase y)) := by
    apply (xor_eq_iff _ _ _).mp
    simpa only [color, hslo, hsphase] using hsum
  have hyf : f (A.lo y) (A.hi y) = Bool.xor e (A.phase y) :=
    (xor_eq_iff _ _ _).mp hyc
  have hne : f (A.lo y) (A.hi (x + y)) ≠ f (A.lo y) (A.hi y) := by
    rw [hsumf, hyf]
    exact xor_not_ne e (A.phase y)
  rcases A.hi_add_cases (hH.1 x hx) (hH.1 y hy) hhi with heq | heq
  · exact False.elim (hne (congrArg (f (A.lo y)) heq))
  · exact ⟨heq, by simpa only [heq] using hne⟩

theorem no_finite_anchors_and_tail_maxima
    (A : TernaryReductionData M) (f : M → M → Bool)
    {H : Set M} {e : Bool}
    (hU : Unbounded H) (hH : Homogeneous (color A f) H e) (hf : Stable f)
    (hAnchors : ∀ d : Bool, ∃ D : M,
      ∀ y ∈ H, A.phase y = d →
        ∃ x ∈ H, A.phase x = d ∧ A.lo x = A.lo y ∧ x ≤ D)
    (hMaxima : ∀ (d : Bool) (D : M),
      (∃ y ∈ H, A.phase y = d ∧ A.hi D < A.hi y) →
      ∃ u ∈ H, A.phase u = d ∧ A.hi D < A.hi u ∧
        ∀ v ∈ H, A.phase v = d → A.hi D < A.hi v → A.lo v ≤ A.lo u) :
    False := by
  obtain ⟨d, hd⟩ := exists_unbounded_phase_image H id A.phase hU
  have hHigh : ∀ b : M, ∃ y ∈ H, A.phase y = d ∧ b < A.hi y := by
    intro b
    obtain ⟨C, hC⟩ := A.hi_cofinal b
    obtain ⟨y, hy, hyp, hyC⟩ := hd C
    exact ⟨y, hy, hyp, hC y hyC⟩
  obtain ⟨D, hD⟩ := hAnchors d
  obtain ⟨u, hu, hup, huD, huMax⟩ := hMaxima d D (hHigh (A.hi D))
  obtain ⟨j, S, hS⟩ := hf (A.lo u)
  obtain ⟨v, hv, hvp, hvhigh⟩ := hHigh (max (A.hi u) S)
  have huvhi : A.hi u < A.hi v := lt_of_le_of_lt (le_max_left _ _) hvhigh
  have hSv : S < A.hi v := lt_of_le_of_lt (le_max_right _ _) hvhigh
  have hvD : A.hi D < A.hi v := lt_trans huD huvhi
  obtain ⟨x, hx, hxp, hxlo, hxD⟩ := hD v hv hvp
  have hxhi : A.hi x < A.hi v := lt_of_le_of_lt (A.hi_mono hxD) hvD
  have hxp' : A.phase x = A.phase v := hxp.trans hvp.symm
  obtain ⟨hxvhi, hvChange⟩ := anchor_forces_change A f hH hx hv hxlo hxp' hxhi
  have hDu : D < u := lt_of_hi_lt A huD
  have hxu : x ≤ u := hxD.trans (le_of_lt hDu)
  have hsum_ge : A.hi v + 1 ≤ A.hi (u + v) := by
    rw [← hxvhi]
    exact A.hi_mono (add_le_add hxu (le_refl v))
  have huvsum : A.hi (u + v) = A.hi v + 1 := by
    rcases A.hi_add_cases (hH.1 u hu) (hH.1 v hv) huvhi with heq | heq
    · rw [heq] at hsum_ge
      exact False.elim (not_le_of_gt (ExpArith.lt_add_one (A.hi v)) hsum_ge)
    · exact heq
  have huvlo : A.lo u ≤ A.lo v := by
    by_contra hn
    have hlt : A.lo v < A.lo u := lt_of_not_ge hn
    obtain ⟨hslo, hsphase⟩ := A.add_low_of_lt (hH.1 v hv) (hH.1 u hu) hlt
    have hslo' : A.lo (u + v) = A.lo v := by
      simpa only [add_comm v u] using hslo
    have hsphase' : A.phase (u + v) = A.phase v := by
      simpa only [add_comm v u] using hsphase
    have hsum := hH.2.2 u hu v hv (lt_of_hi_lt A huvhi)
    have hsum' : Bool.xor (f (A.lo v) (A.hi v + 1)) (A.phase v) = e := by
      simpa only [color, hslo', hsphase', huvsum] using hsum
    have hval1 := (xor_eq_iff _ _ _).mp hsum'
    have hval0 := (xor_eq_iff _ _ _).mp (hH.2.1 v hv)
    exact hvChange (hval1.trans hval0.symm)
  have hvulo : A.lo v = A.lo u := le_antisymm (huMax v hv hvp hvD) huvlo
  have hzero : f (A.lo v) (A.hi v) = j := by
    rw [hvulo]
    exact hS _ (le_of_lt hSv)
  have hone : f (A.lo v) (A.hi v + 1) = j := by
    rw [hvulo]
    exact hS _ ((le_of_lt hSv).trans (le_of_lt (ExpArith.lt_add_one _)))
  exact hvChange (hone.trans hzero.symm)

theorem limit_color_of_member (A : TernaryReductionData M)
    (f : M → M → Bool) {H : Set M} {e : Bool}
    (hH : Homogeneous (color A f) H e) (hf : Stable f)
    (hLow : ∀ b : M, ∃ y ∈ H, b < A.lo y)
    {h : M} (hh : h ∈ H) :
    ∃ S : M, ∀ s : M, S ≤ s →
      f (A.lo h) s = Bool.xor e (A.phase h) := by
  obtain ⟨j, S, hS⟩ := hf (A.lo h)
  obtain ⟨y, hy, hylo⟩ := hLow (max (A.hi h) S)
  have hhiloy : A.hi h < A.lo y := lt_of_le_of_lt (le_max_left _ _) hylo
  have hSloy : S < A.lo y := lt_of_le_of_lt (le_max_right _ _) hylo
  have hhloy : A.lo h < A.lo y := lt_of_le_of_lt (A.lo_le_hi (hH.1 h hh)) hhiloy
  obtain ⟨hslo, hsphase⟩ := A.add_low_of_lt (hH.1 h hh) (hH.1 y hy) hhloy
  have hhiy : A.hi h < A.hi y := lt_of_lt_of_le hhiloy (A.lo_le_hi (hH.1 y hy))
  have hsum := hH.2.2 h hh y hy (lt_of_hi_lt A hhiy)
  have hSsum : S ≤ A.hi (h + y) :=
    ((le_of_lt hSloy).trans (A.lo_le_hi (hH.1 y hy))).trans
      (A.hi_mono (show y ≤ h + y from le_add_self))
  have hj : j = Bool.xor e (A.phase h) := by
    apply (xor_eq_iff _ _ _).mp
    simpa only [color, hslo, hsphase, hS _ hSsum] using hsum
  exact ⟨S, fun s hs ↦ (hS s hs).trans hj⟩

end BoundedHindman
