import OrthExtremal

/-! Local cardinalities and the three operation counts at equality
in the square and cube bounds for Problem 15.7. -/

namespace Orth
open OrthCost Finset Function

namespace Profile

variable {X : Type*} [Fintype X] {f : Op X} {p d m : ℕ}

private theorem fiber_pos (f : Op X) (e : X) : 0 < Nat.card (Fiber f e) :=
  Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩

private theorem center_pos (f : Op X) (e : X) : 0 < Nat.card (CenterAt f e) :=
  Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩

/-- Commuting with e forces membership in both principal ideals. -/
theorem center_le (ha : Assoc f) (hb : Balanced f) (e : X) :
    Nat.card (CenterAt f e) ≤ Nat.card (Intersection f e) := by
  let g : CenterAt f e → Intersection f e := fun y =>
    ⟨y.val,back ha hb (x := y.val) (y := e) ⟨y.val,y.property.symm⟩,
      back ha.rev_op hb.rev_op (x := y.val) (y := e) ⟨y.val,y.property⟩⟩
  exact Nat.card_le_card_of_injective g
    (fun _ _ he => Subtype.ext (congrArg (fun y : Intersection f e => y.val) he))

/-- A full intersection gives an identity u. At u the commuting count
is the entire order, ruling out this case even when p = 2. -/
private theorem nonfull (ha : Assoc f) (hb : Balanced f) (e : X)
    (hc : ∀ y, cost f y = m) (hlt : m < Nat.card X + 2) :
    Nat.card (Intersection f e) ≠ Nat.card X := by
  intro hfull
  have hall (x : X) : x ∈ Intersection f e := by
    have h : Bijective (@Subtype.val X (fun a => a ∈ Intersection f e)) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hfull⟩
    obtain ⟨y,rfl⟩ := h.2 x
    exact y.property
  obtain ⟨u,hu⟩ := (hall e).2
  change f u e = e at hu
  have hcomm (x : X) : f x u = f u x := by
    have hx : f u x = x := by
      obtain ⟨y,rfl⟩ := (hall x).1
      rw [← ha,hu]
    rw [hx]
    exact cancel ha.rev_op hb.rev_op e e (hall (f x u)).2 (hall x).2
      (show f (f x u) e = f x e by rw [ha,hu])
  have hge : Nat.card X ≤ Nat.card (CenterAt f u) :=
    Nat.card_le_card_of_injective (fun x => ⟨x,hcomm x⟩)
      (fun _ _ he => congrArg Subtype.val he)
  have h := hc u
  change Nat.card (Fiber (rev f) u) + Nat.card (Fiber f u) + Nat.card (CenterAt f u) = m at h
  have h1 := fiber_pos f u
  have h2 := fiber_pos (rev f) u
  omega

private theorem small_factor {a b c : ℕ} (hp : Nat.Prime p)
    (hprod : a*b*c = p^d) (hsum : a+b+c = m) (hm : m ≤ p^2+2)
    (hlt : m < p^d+2) (hb : 0 < b) (hc : 0 < c) : a = 1 ∨ a = p := by
  have ha : a < p^2 := by
    by_contra! hge
    have h1 : b = 1 := by omega
    have h2 : c = 1 := by omega
    rw [h1,h2,mul_one,mul_one] at hprod
    omega
  obtain ⟨i,_,he⟩ := (Nat.dvd_prime_pow hp).mp
    (show a ∣ p^d from ⟨b*c,by rw [← mul_assoc,hprod]⟩)
  have hi : i < 2 := by
    by_contra! h
    exact ha.not_ge (he.symm ▸ Nat.pow_le_pow_right hp.pos h)
  have ht : i = 0 ∨ i = 1 := by omega
  rcases ht with rfl | rfl <;> simp_all only [pow_zero,pow_one,true_or,or_true]

private theorem local_sizes (hp : Nat.Prime p) (hd : d ≤ 3) (hn : Nat.card X = p^d)
    (hm : m ≤ p^2 + 2) (hlt : m < p^d+2)
    (ha : Assoc f) (hb : Balanced f) (hc : ∀ y, cost f y = m) (e : X) :
    (Nat.card (Fiber f e) = 1 ∨ Nat.card (Fiber f e) = p) ∧
    (Nat.card (Fiber (rev f) e) = 1 ∨ Nat.card (Fiber (rev f) e) = p) ∧
    (Nat.card (Intersection f e) = 1 ∨ Nat.card (Intersection f e) = p) ∧
    Nat.card (Fiber f e) + Nat.card (Fiber (rev f) e) + Nat.card (Intersection f e) = m ∧
    Nat.card (CenterAt f e) = Nat.card (Intersection f e) := by
  have ht := (triple_factor ha hb e).trans hn
  have hdiv : Nat.card (Intersection f e) ∣ p^d := ⟨_,ht.symm.trans (mul_comm _ _)⟩
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hid : i ≠ d := by
    intro heq
    apply nonfull ha hb e hc (by rw [hn]; exact hlt)
    rw [hn,he,heq]
  have hce : Nat.card (CenterAt f e) = Nat.card (Intersection f e) := by
    refine le_antisymm (center_le ha hb e) ?_
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [he,pow_zero]
      exact center_pos f e
    · rw [pow_one] at he
      have h := intersection_center ha hb e hp (.inl he)
      have hle : p ≤ p^2 := by nlinarith [hp.two_le]
      omega
    · have h := intersection_center ha hb e hp (.inr (.inl he))
      omega
  have hsum := hc e
  change Nat.card (Fiber (rev f) e) + Nat.card (Fiber f e) + Nat.card (CenterAt f e) = m at hsum
  rw [hce,add_comm (Nat.card (Fiber (rev f) e))] at hsum
  have hpos := lt_of_lt_of_eq (center_pos f e) hce
  refine ⟨small_factor hp ht hsum hm hlt (fiber_pos _ _) hpos,?_,?_,hsum,hce⟩
  · exact small_factor hp (by rw [mul_comm _ (Nat.card (Fiber f e)),ht])
      (by rw [add_comm _ (Nat.card (Fiber f e)),hsum]) hm hlt (fiber_pos f e) hpos
  · exact small_factor hp (by rw [mul_assoc,mul_comm,ht])
      (by rw [add_assoc,add_comm,hsum]) hm hlt (fiber_pos f e) (fiber_pos (rev f) e)

end Profile

variable {p : ℕ} {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

/-- Every extremal operation on p³ points has three local sizes p. -/
theorem cube_profile (hp : Nat.Prime p) (hn : Fintype.card X = p^3)
    (h : Family f) (hm : Fintype.card A = p^2+p+1) (i : A) (e : X) :
    Nat.card (Fiber (f i) e) = p ∧ Nat.card (Fiber (rev (f i)) e) = p ∧
    Nat.card (Intersection (f i) e) = p := by
  have h2 := hp.two_le
  have hle : 3*p ≤ p^2+2 := by nlinarith
  have hlt : 3*p < p^3+2 := by
    have hpow := Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)
    omega
  have hb := balanced h (by omega) i
  have hc := (cube_extremal hp hn h hm).1.1 i
  obtain ⟨h1,h2',h3,hs,_⟩ := Profile.local_sizes hp (by decide : 3 ≤ 3)
    (by rw [Nat.card_eq_fintype_card,hn]) hle hlt (h.1 i) hb hc e
  omega

/-- In an extremal family on an odd prime square, one size equals 1,
and the other two equal p. -/
theorem square_profile (hp : Nat.Prime p) (ho : Odd p) (hn : Fintype.card X = p^2)
    (h : Family f) (hm : Fintype.card A = 3*(p+1)/2) (i : A) (e : X) :
    (Nat.card (Fiber (f i) e) = 1 ∧ Nat.card (Fiber (rev (f i)) e) = p ∧
      Nat.card (Intersection (f i) e) = p) ∨
    (Nat.card (Fiber (f i) e) = p ∧ Nat.card (Fiber (rev (f i)) e) = 1 ∧
      Nat.card (Intersection (f i) e) = p) ∨
    (Nat.card (Fiber (f i) e) = p ∧ Nat.card (Fiber (rev (f i)) e) = p ∧
      Nat.card (Intersection (f i) e) = 1) := by
  have h2 := hp.two_le
  have hlt : 2*p+1 < p^2+2 := by nlinarith
  have hb := balanced h (by omega) i
  have hc := (square_extremal hp ho hn h hm).1.1 i
  obtain ⟨h1,h2',h3,hs,_⟩ := Profile.local_sizes hp (by decide : 2 ≤ 3)
    (by rw [Nat.card_eq_fintype_card,hn]) hlt.le hlt (h.1 i) hb hc e
  omega

namespace Profile

private theorem count_ones (hp : Nat.Prime p) (ho : Odd p)
    (hm : Fintype.card A = 3*(p+1)/2) (w : A → ℕ)
    (hw : ∀ i, w i = 1 ∨ w i = p)
    (hs : (∑ i, w i) + 1 = p^2 + Fintype.card A) :
    Nat.card {i // w i = 1} = (p+1)/2 := by
  classical
  have h2 := hp.two_le
  have he (i : A) : w i + (if w i = 1 then 1 else 0)*(p-1) = p := by
    split <;> have hi := hw i <;> omega
  have total := sum_const_nat (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,← sum_mul,sum_boole,card_univ,Nat.cast_id,
    ← Fintype.card_subtype,← Nat.card_eq_fintype_card] at total
  obtain ⟨k,hk⟩ := ho
  have hm' : Fintype.card A = 3*(k+1) := by omega
  have hd : p-1 = 2*k := by omega
  rw [hd,hm',hk] at total
  rw [hm',hk] at hs
  rw [show (p+1)/2 = k+1 by omega]
  apply Nat.mul_right_cancel (show 0 < 2*k by omega)
  nlinarith

end Profile

/-- Each of the three positions for the singleton occurs equally often. -/
theorem square_type_counts (hp : Nat.Prime p) (ho : Odd p) (hn : Fintype.card X = p^2)
    (h : Family f) (hm : Fintype.card A = 3*(p+1)/2) (e : X) :
    Nat.card {i // Nat.card (Fiber (f i) e) = 1} = (p+1)/2 ∧
    Nat.card {i // Nat.card (Fiber (rev (f i)) e) = 1} = (p+1)/2 ∧
    Nat.card {i // Nat.card (Intersection (f i) e) = 1} = (p+1)/2 := by
  let a (i : A) := Nat.card (Fiber (f i) e)
  let b (i : A) := Nat.card (Fiber (rev (f i)) e)
  let c (i : A) := Nat.card (Intersection (f i) e)
  have h2 := hp.two_le
  have hsize (i : A) :
      (a i = 1 ∨ a i = p) ∧ (b i = 1 ∨ b i = p) ∧ (c i = 1 ∨ c i = p) ∧
      a i + b i + c i = 2*p+1 ∧ Nat.card (CenterAt (f i) e) = c i := by
    have hlt : 2*p+1 < p^2+2 := by nlinarith
    exact Profile.local_sizes hp (by decide : 2 ≤ 3) (by rw [Nat.card_eq_fintype_card,hn])
      hlt.le hlt (h.1 i) (balanced h (by omega) i) ((square_extremal hp ho hn h hm).1.1 i) e
  have total := sum_const_nat (s := univ) (fun i _ => (hsize i).2.2.2.1)
  rw [sum_add_distrib,sum_add_distrib,card_univ] at total
  have sb : (∑ i, b i) + 1 ≤ p^2 + Fintype.card A := by
    rw [← hn]
    exact collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
  have sa : (∑ i, a i) + 1 ≤ p^2 + Fintype.card A := by
    rw [← hn]
    exact collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
  have sc : (∑ i, c i) + 1 ≤ p^2 + Fintype.card A := by
    have he : (∑ i, c i) = ∑ i, Nat.card (CenterAt (f i) e) :=
      sum_congr rfl (fun i _ => (hsize i).2.2.2.2.symm)
    rw [he,← hn]
    exact collision h e (fun x => (x,e)) (fun x => (e,x)) (fun _ he => (Prod.mk.inj he).1)
  have hs : Fintype.card A * (2*p+1) + 3 = 3*(p^2 + Fintype.card A) := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,show Fintype.card A = 3*(k+1) by omega]
    ring
  exact ⟨Profile.count_ones hp ho hm a (fun i => (hsize i).1) (by omega),
    Profile.count_ones hp ho hm b (fun i => (hsize i).2.1) (by omega),
    Profile.count_ones hp ho hm c (fun i => (hsize i).2.2.1) (by omega)⟩

namespace Profile

variable {g : Op X}

private theorem row_card_le (ha : Assoc g) (hb : Balanced g) (x y : X) :
    Nat.card (Row g x) ≤ Nat.card (Row g y) := by
  let l : Row g x → Row g y := fun b => ⟨g y b.val,b.val,rfl⟩
  exact Nat.card_le_card_of_injective l (fun a b h =>
    Subtype.ext (cancel ha hb y x a.property b.property (congrArg Subtype.val h)))

theorem fiber_constant (ha : Assoc g) (hb : Balanced g) (x y : X) :
    Nat.card (Fiber g x) = Nat.card (Fiber g y) := by
  have he := le_antisymm (row_card_le ha hb x y) (row_card_le ha hb y x)
  have hpos : 0 < Nat.card (Row g x) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x,self_mem ha hb x⟩⟩,inferInstance⟩
  apply Nat.mul_right_cancel hpos
  rw [factor ha hb x,he,factor ha hb y]

theorem intersection_constant (ha : Assoc g) (hb : Balanced g) (x y : X) :
    Nat.card (Intersection g x) = Nat.card (Intersection g y) := by
  apply Nat.mul_left_cancel (Nat.mul_pos (fiber_pos g x) (fiber_pos (rev g) x))
  rw [triple_factor ha hb x,fiber_constant ha hb x y,
    fiber_constant ha.rev_op hb.rev_op x y,triple_factor ha hb y]

omit [Fintype X] [Fintype A] in
private theorem count_uniform (w : A → X → ℕ) (e : X)
    (hw : ∀ i x, w i x = w i e) :
    Nat.card {i // ∀ x, w i x = 1} = Nat.card {i // w i e = 1} := by
  exact Nat.card_congr
    { toFun := fun i => ⟨i.val,i.property e⟩
      invFun := fun i => ⟨i.val,fun x => (hw i.val x).trans i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Profile

/-- The operation types are independent of the chosen diagonal point. -/
theorem square_global_counts (hp : Nat.Prime p) (ho : Odd p) (hn : Fintype.card X = p^2)
    (h : Family f) (hm : Fintype.card A = 3*(p+1)/2) :
    Nat.card {i // ∀ e, Nat.card (Fiber (f i) e) = 1} = (p+1)/2 ∧
    Nat.card {i // ∀ e, Nat.card (Fiber (rev (f i)) e) = 1} = (p+1)/2 ∧
    Nat.card {i // ∀ e, Nat.card (Intersection (f i) e) = 1} = (p+1)/2 := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by
    rw [hn]; exact Nat.pow_pos hp.pos)
  have hb : ∀ i, Balanced (f i) := balanced h (by have := hp.two_le; omega)
  obtain ⟨ha,hb',hc⟩ := square_type_counts hp ho hn h hm e
  exact ⟨(Profile.count_uniform (fun i x => Nat.card (Fiber (f i) x)) e
      (fun i x => Profile.fiber_constant (h.1 i) (hb i) x e)).trans ha,
    (Profile.count_uniform (fun i x => Nat.card (Fiber (rev (f i)) x)) e
      (fun i x => Profile.fiber_constant (Assoc.rev_op (h.1 i)) (hb i).rev_op x e)).trans hb',
    (Profile.count_uniform (fun i x => Nat.card (Intersection (f i) x)) e
      (fun i x => Profile.intersection_constant (h.1 i) (hb i) x e)).trans hc⟩

end Orth
