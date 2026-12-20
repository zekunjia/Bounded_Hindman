import Bounded_Hindman.VisitLimits

namespace BoundedHindman.VisitCount
open ExpArith ReindexAction Filter
variable {M : Type*} [ExpArith M] {S : Set (Set M)}

variable {h : ModelsACA0 M S} {u : M} {x y z w q : CodedWord M S 3}
  {T : WordTree M S 3 2} {N : M → M} {l t : M}

theorem Hit.mono (ha : Hit h u x q l t) {L : M} (hl : l ≤ L) : Hit h u x q L t := by
  obtain ⟨i,j,hi,hij,hiu,hju⟩ := ha
  exact ⟨i,j,hi.trans hl,hij,hiu,hju⟩

theorem Hit.copy (ha : Hit h u x q l t)
    (he : WordAgree x y (l + mUnpair1 u)) : Hit h u y q l t := by
  obtain ⟨i,j,hi,hij,hiu,hju⟩ := ha
  exact ⟨i,j,hi,hij, fun a ha ↦ (hiu a ha).trans (he (i+a) (add_lt_add_of_le_of_lt hi ha)),hju⟩

theorem Hit.move {n : M} (ha : Hit h u (oneSidedShift.act h n x) q l t) :
    Hit h u x q (l+n) (t+n) := by
  obtain ⟨i,j,hi,hij,hiu,hju⟩ := ha
  refine ⟨i+n,j,add_le_add hi le_rfl,by rw [← hij]; ac_rfl,?_,hju⟩
  rwa [act_add]

theorem count_hit_mono (h : ModelsACA0 M S) (u : M) (x q : CodedWord M S 3)
    (n : M) {a b : M} (hab : a ≤ b) :
    count (Hit h u x q a) n ≤ count (Hit h u x q b) n :=
  mono h (arith_hit h u x q a) (arith_hit h u x q b) n (fun _ _ hi ↦ hi.mono hab)

theorem count_hit_move (h : ModelsACA0 M S) (u : M) (x q : CodedWord M S 3) (l n a : M) :
    count (Hit h u (oneSidedShift.act h a x) q l) n ≤ count (Hit h u x q (l+a)) n + a :=
  (mono h (arith_hit h u _ q l) (Q := fun i ↦ Hit h u x q (l+a) (i+a))
    (arith_shift (arith_hit h u x q _) a) n (fun _ _ hi ↦ hi.move)).trans
      (shift_le h (arith_hit h u x q _) n a)

theorem Balanced.uniform (balance : Balanced h u w q N)
    (hN : ∀ i, i < N i) (hinv : T.ForwardInvariant h oneSidedShift) (hw : T.HasPath w) (hret : T.UniformCylinderReturns h oneSidedShift)
    (k : M) : ∃ L : M, ∀ x, T.HasPath x → ∀ l : M, ∀ z, T.HasPath z →
      ∀ᶠ i in atTop, k * count (Hit h u x q l) (N i) ≤
        k * count (Hit h u z q L) (N i) + N i := by
  obtain ⟨b,a,m,hlow,hup⟩ := balance (2*k)
  obtain ⟨c,hc⟩ := exists_wordPrefix h.1 three_width (oneSidedShift.act h a w) (m + mUnpair1 u)
  have hw' : T.HasPath (oneSidedShift.act h a w) := hinv w hw a
  obtain ⟨R,_,hR⟩ := hret _ (hc.isCodedSeq h.1.1.1)
    ⟨_,hw',(nodeAgrees_pair_iff h.1.1.1 _).mpr hc.2⟩
  refine ⟨m+R,fun x hx l z hz ↦ ?_⟩
  obtain ⟨j,hj⟩ := hret.denseOrbits h three_width T _ w hw x hx (l + mUnpair1 u)
  obtain ⟨n,_,hn,hz'⟩ := hR z hz 0
  rw [zero_add] at hn
  have he : WordAgree (oneSidedShift.act h a w) (oneSidedShift.act h n z) (m + mUnpair1 u) :=
    fun i hi ↦ (hc.2 i hi).symm.trans ((nodeAgrees_pair_iff h.1.1.1 _).mp hz' i hi)
  filter_upwards [hlow, hup j l, eventually_ge_atTop (2*k*n)] with i hlo hhi hi
  have hleft := mono h (arith_hit h u x q l) (arith_hit h u (oneSidedShift.act h j w) q l)
    (N i) (fun _ _ hh ↦ hh.copy hj.symm)
  have hright := (mono h (arith_hit h u _ q m) (arith_hit h u _ q m) (N i)
    (fun _ _ hh ↦ hh.copy he)).trans ((count_hit_move h u z q m (N i) n).trans
      (add_le_add (count_hit_mono h u z q _ (add_le_add le_rfl hn)) le_rfl))
  have heq := (mul_le_mul_right hleft (2*k)).trans hhi.le
  have hh := hlo.trans (mul_le_mul_right hright (2*k))
  rw [mul_add] at hh
  rw [add_mul, one_mul] at heq
  have hh' := heq.trans (add_le_add (hh.trans (add_le_add le_rfl (hi.trans (hN i).le))) le_rfl)
  rw [mul_assoc, mul_assoc, add_assoc, ← two_mul, ← mul_add] at hh'
  exact le_of_mul_le_mul_left hh' ExpArith.two_pos

/-- The union of the two finite sections costs at most one section
and an error of 1/k, along our selected lengths. -/
def Near (h : ModelsACA0 M S) (T : WordTree M S 3 2) (u : M) (q : CodedWord M S 3)
    (N : M → M) (k : M) (x y : CodedWord M S 3) : Prop :=
  ∀ l : M, ∀ z, T.HasPath z → ∃ L : M, ∀ᶠ i in atTop,
    k * count (fun t ↦ Hit h u x q l t ∨ Hit h u y q l t) (N i) ≤
      k * count (Hit h u z q L) (N i) + N i

private theorem thirds {k n a b c d e f : M}
    (ht : a+b ≤ c+d)
    (hc : 3*k*c ≤ 3*k*e+n) (he : 3*k*e ≤ 3*k*b+n)
    (hd : 3*k*d ≤ 3*k*f+n) : k*a ≤ k*f+n := by
  have ht' := mul_le_mul_right ht (3*k)
  rw [mul_add, mul_add] at ht'
  have hh := ht'.trans (add_le_add (hc.trans (add_le_add he le_rfl)) hd)
  have hb : 3 * (k*a) + 3*k*b ≤ 3 * (k*f+n) + 3*k*b := by
    rw [← mul_assoc]
    exact hh.trans_eq (by ring)
  exact le_of_mul_le_mul_left (le_of_add_le_add_right hb) three_pos

private theorem near_close (bal : Balanced h u w q N)
    (hN : ∀ i, i < N i) (hinv : T.ForwardInvariant h oneSidedShift) (hw : T.HasPath w)
    (hret : T.UniformCylinderReturns h oneSidedShift) (k : M) :
    ∃ m, ∀ x y, T.HasPath x → T.HasPath y → WordAgree x y m → Near h T u q N k x y := by
  obtain ⟨B,hB⟩ := bal.uniform hN hinv hw hret (3*k)
  refine ⟨B + mUnpair1 u,fun x y hx hy he l z hz ↦ ⟨B,?_⟩⟩
  filter_upwards [hB x hx (max l B) x hx, hB y hy (max l B) z hz] with i h1 h2
  have ha := arith_hit h u x q l
  have hb := arith_hit h u x q B
  have hc := arith_hit h u y q l
  apply thirds _ h1 (le_self_add) h2
  refine (union_triangle h ha hb hc (N i)).trans (add_le_add ?_ ?_)
  · exact mono h (P := fun t ↦ Hit h u x q l t ∨ Hit h u x q B t)
      (ha.or hb) (arith_hit h u x q (max l B)) _
      (fun _ _ hh ↦ hh.elim (fun e ↦ e.mono (le_max_left ..))
        (fun e ↦ e.mono (le_max_right ..)))
  · exact mono h (P := fun t ↦ Hit h u x q B t ∨ Hit h u y q l t)
      (hb.or hc) (arith_hit h u y q (max l B)) _
      (fun _ _ hh ↦ hh.elim (fun e ↦ (e.copy he).mono (le_max_right ..))
        (fun e ↦ e.mono (le_max_left ..)))

private theorem near_comp (bal : Balanced h u w q N)
    (hN : ∀ i, i < N i) (hinv : T.ForwardInvariant h oneSidedShift) (hw : T.HasPath w)
    (hret : T.UniformCylinderReturns h oneSidedShift) (k : M) :
    ∀ x y z, T.HasPath x → T.HasPath y → T.HasPath z →
      Near h T u q N (3*k) x y → Near h T u q N (3*k) y z → Near h T u q N k x z := by
  obtain ⟨B,hB⟩ := bal.uniform hN hinv hw hret (3*k)
  intro x y z _ hy _ hxy hyz l v hv
  let m := max l B
  obtain ⟨e,he⟩ := hxy m y hy
  obtain ⟨f,hf⟩ := hyz m v hv
  refine ⟨f,?_⟩
  filter_upwards [he,hB y hy e y hy,hf] with idx h1 h2 h3
  apply thirds _ h1 h2 h3
  have hh (a b : CodedWord M S 3) {i j : M} (hi : i ≤ m) (hj : j ≤ m) :
      count (fun t ↦ Hit h u a q i t ∨ Hit h u b q j t) (N idx) ≤
      count (fun t ↦ Hit h u a q m t ∨ Hit h u b q m t) (N idx) :=
    mono h (P := fun t ↦ Hit h u a q i t ∨ Hit h u b q j t)
      (Q := fun t ↦ Hit h u a q m t ∨ Hit h u b q m t)
      ((arith_hit h u a q i).or (arith_hit h u b q j))
      ((arith_hit h u a q m).or (arith_hit h u b q m)) _
      (fun _ _ h' ↦ h'.imp (fun t ↦ t.mono hi) (fun t ↦ t.mono hj))
  exact (union_triangle h (arith_hit h u x q l) (arith_hit h u y q B)
    (arith_hit h u z q l) _).trans (add_le_add (hh x y (le_max_left ..) (le_max_right ..))
      (hh y z (le_max_right ..) (le_max_left ..)))

private theorem near_symm {k : M} (he : Near h T u q N k x y) :
    Near h T u q N k y x := by
  intro l v hv
  simpa only [or_comm] using he l v hv

private theorem near_shift (hN : ∀ i, i < N i) (hinv : T.ForwardInvariant h oneSidedShift)
    {k : M} (he : Near h T u q N (2*k) x y) (n : M) :
    Near h T u q N k (oneSidedShift.act h n x) (oneSidedShift.act h n y) := by
  intro l z hz
  obtain ⟨L,hL⟩ := he (l+n) _ (hinv z hz n)
  refine ⟨L+n,?_⟩
  let P := fun t ↦ Hit h u x q (l+n) t ∨ Hit h u y q (l+n) t
  let Q := fun t ↦ Hit h u (oneSidedShift.act h n x) q l t ∨
      Hit h u (oneSidedShift.act h n y) q l t
  have hp : ArithDefinable S (fun v : Fin 1 → M ↦ P (v 0)) :=
    (arith_hit h u x q _).or (arith_hit h u y q _)
  have hq : ArithDefinable S (fun v : Fin 1 → M ↦ Q (v 0)) :=
    (arith_hit h u _ q _).or (arith_hit h u _ q _)
  filter_upwards [hL,eventually_ge_atTop (2*k*n + 2*k*n)] with i h1 h2
  have hm := (mono h (P := Q) (Q := fun t ↦ P (t+n)) hq (arith_shift hp n) (N i)
    (fun _ _ hv ↦ hv.imp Hit.move Hit.move)).trans (shift_le h hp (N i) n)
  have ht := mul_le_mul_right hm (2*k)
  rw [mul_add] at ht
  have ht' := h1.trans (add_le_add (mul_le_mul_right (count_hit_move h u z q L (N i) n) (2*k)) le_rfl)
  rw [mul_add] at ht'
  have hh := ht.trans (add_le_add ht' le_rfl)
  rw [add_right_comm (2*k*_ + _) (N i), add_assoc (2*k*_ ) (2*k*n)] at hh
  have hj := hh.trans (add_le_add (add_le_add le_rfl (h2.trans (hN i).le)) le_rfl)
  rw [mul_assoc, mul_assoc, add_assoc, ← two_mul, ← mul_add] at hj
  exact le_of_mul_le_mul_left hj ExpArith.two_pos

def Balanced.returnTest (bal : Balanced h u w q N) (hN : ∀ i, i < N i)
    (hinv : T.ForwardInvariant h oneSidedShift) (hw : T.HasPath w)
    (hret : T.UniformCylinderReturns h oneSidedShift) : ReturnTest h T where
  near := Near h T u q N
  close := near_close bal hN hinv hw hret
  symm := fun _ _ e ↦ near_symm e
  comp := fun k ↦ ⟨3*k, near_comp bal hN hinv hw hret k⟩
  shift := fun k ↦ ⟨2*k,fun _ _ _ _ e n ↦ near_shift hN hinv e n⟩

end BoundedHindman.VisitCount
