import DenseKernel

/-! Rigidity at the large-prime fourth-power upper bound.
The exponent count extends the earlier numerical argument in Obstruction.lean. -/
namespace Orth.Dense
open OrthCost Finset
variable {A X : Type*} [Fintype A] [Fintype X] {p q : ℕ}

private theorem line (hp : 17 ≤ p) (d : ℕ) (hd : d ≤ 4) :
    2*p+p^2*d ≤ p^d+p^2+p*d := by
  have t : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl <;>
    nlinarith [Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 2 ≤ 3),
      Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 2 ≤ 4),
      Nat.mul_le_mul_right (p^2) hp, Nat.mul_le_mul_right (p^3) hp]

private theorem limit (hp : 17 ≤ p) (hq : q + 2*p = p^2 + 6) (hm : Fintype.card A = 3*q)
    (d : A → ℕ) (hd : ∀ i, d i ≤ 4)
    (h : (∑ i, p^(d i)) + 1 ≤ p^4 + Fintype.card A) :
    (∑ i, d i) ≤ 4*q ∧ ((∑ i, d i) = 4*q → ∀ i, 0 < d i) := by
  classical
  have key (j : A) :
      (p^2-p)*(∑ i, d i) + (if d j = 0 then (p-1)^2 else 0) ≤
      (p^2-p)*(4*q) + (p-1)*(p-17) := by
    have aux (i : A) : 2*p + p^2*d i + (if i = j then
        (if d j = 0 then (p-1)^2 else 0) else 0) ≤ p^(d i) + p^2 + p*d i := by
      split
      · next hi =>
        subst i
        split
        · next hz => rw [hz]; nlinarith [show p-1+1=p by omega]
        · simpa using line hp (d j) (hd j)
      · simpa using line hp (d i) (hd i)
    have ht := sum_le_sum (s := univ) (fun i _ => aux i)
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,Fintype.sum_ite_eq',hm] at ht
    rw [hm] at h
    zify [show p ≤ p^2 by nlinarith,show 1 ≤ p by omega,hp] at ht h hq ⊢
    linarith only [ht,h,congrArg (fun x : ℤ => x * ((p:ℤ)^2 + 2*p - 3)) hq]
  constructor
  · by_contra! bad
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by
      have : 0 < q := by nlinarith
      omega)
    have hgap : (p-1)*(p-17) < p^2-p := by
      zify [show p ≤ p^2 by nlinarith,show 1 ≤ p by omega,hp]; nlinarith
    have hmul := Nat.mul_le_mul_left (p^2-p) (show 4*q+1 ≤ ∑ i, d i by omega)
    rw [mul_add,mul_one] at hmul
    have := key j
    omega
  · intro hs j
    by_contra! hz
    have t := key j
    simp only [hs,show d j = 0 by omega,ite_true] at t
    have := Nat.mul_lt_mul_of_pos_left (by omega : p-17 < p-1) (by omega : 0 < p-1)
    rw [pow_two (p-1)] at t
    omega

def Exact (p q : ℕ) (w : A → ℕ) : Prop :=
  Nat.card {i // w i = p^2} = q ∧ (∑ i, w i) = (p^2+2*p)*q

private theorem exact_axis (hp : 17 ≤ p) (hm : Fintype.card A = 3*q)
    (d w : A → ℕ) (hw : ∀ i, w i = p ^ d i) (hd : ∀ i, d i = 1 ∨ d i = 2)
    (hs : (∑ i, d i) = 4*q) : Exact p q w := by
  classical
  have he (i : A) : d i = 1 + (if w i = p^2 then 1 else 0) ∧
      w i + p*(if w i = p^2 then 1 else 0) = p + p^2*(if w i = p^2 then 1 else 0) := by
    rcases hd i with h|h <;> simp [hw,h,show p ≠ p^2 by nlinarith,add_comm]
  have h₁ := sum_congr (s₁ := univ) rfl (fun i _ => (he i).1)
  rw [sum_add_distrib,sum_const,card_univ,hm,smul_eq_mul,mul_one,hs] at h₁
  have hx : (∑ i, if w i = p^2 then 1 else 0) = q := by omega
  refine ⟨by simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,sum_boole,Nat.cast_id] using hx,?_⟩
  have h₂ := sum_congr (s₁ := univ) rfl (fun i _ => (he i).2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hx,sum_const,card_univ,hm,
    smul_eq_mul] at h₂
  linarith only [h₂]

theorem restriction (hp : Nat.Prime p) (hp' : 17 ≤ p)
    (hq : q + 2*p = p^2 + 6) (hm : Fintype.card A = 3*q)
    (a b c : A → ℕ) (ht : ∀ i, a i * b i * c i = p^4)
    (ha : (∑ i, a i) + 1 ≤ p^4 + Fintype.card A)
    (hb : (∑ i, b i) + 1 ≤ p^4 + Fintype.card A)
    (hc : (∑ i, c i) + 1 ≤ p^4 + Fintype.card A) :
    Exact p q a ∧ Exact p q b ∧ Exact p q c ∧
      ∀ i, (a i = p^2 ∧ b i = p ∧ c i = p) ∨
      (a i = p ∧ b i = p^2 ∧ c i = p) ∨ (a i = p ∧ b i = p ∧ c i = p^2) := by
  have exp (w : A → ℕ) (hw : ∀ i, w i ∣ p^4) : ∃ d : A → ℕ, ∀ i, w i = p^(d i) := by
    choose d _ hd using fun i => (Nat.dvd_prime_pow hp).mp (hw i)
    exact ⟨d,hd⟩
  obtain ⟨x,hx⟩ := exp a (fun i => ⟨b i*c i,by rw [← mul_assoc,ht]⟩)
  obtain ⟨y,hy⟩ := exp b (fun i => ⟨a i*c i,by rw [← mul_assoc,mul_comm (b i),ht]⟩)
  obtain ⟨z,hz⟩ := exp c (fun i => ⟨a i*b i,by rw [mul_comm,ht]⟩)
  have hs (i : A) : x i + y i + z i = 4 := by
    apply (pow_right_strictMono₀ hp.one_lt).injective
    dsimp only
    rw [pow_add,pow_add,← hx,← hy,← hz,ht]
  have total := sum_const_nat (s := univ) (fun i _ => hs i)
  rw [sum_add_distrib,sum_add_distrib,card_univ] at total
  have ax := limit hp' hq hm x (fun i => by have := hs i; omega) (by simpa only [hx] using ha)
  have ay := limit hp' hq hm y (fun i => by have := hs i; omega) (by simpa only [hy] using hb)
  have az := limit hp' hq hm z (fun i => by have := hs i; omega) (by simpa only [hz] using hc)
  have pos (i : A) := And.intro (ax.2 (by omega) i)
    (And.intro (ay.2 (by omega) i) (az.2 (by omega) i))
  refine ⟨exact_axis hp' hm x a hx (fun i => by have := pos i; have := hs i; omega) (by omega),
    exact_axis hp' hm y b hy (fun i => by have := pos i; have := hs i; omega) (by omega),
    exact_axis hp' hm z c hz (fun i => by have := pos i; have := hs i; omega) (by omega),?_⟩
  intro i
  have tx := ax.2 (by omega) i
  have ty := ay.2 (by omega) i
  have tz := az.2 (by omega) i
  have t := hs i
  have cases : (x i = 2 ∧ y i = 1 ∧ z i = 1) ∨ (x i = 1 ∧ y i = 2 ∧ z i = 1) ∨
      (x i = 1 ∧ y i = 1 ∧ z i = 2) := by omega
  rcases cases with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;> simp [hx,hy,hz,u,v,w]


variable {f : A → Op X}

private theorem rigid_axis (hp : 17 ≤ p) (hq : q + 2*p = p^2 + 6)
    (hn : Fintype.card X = p^4) (hm : Fintype.card A = 3*q)
    (h : Family f) (hb : ∀ i, Balanced (f i)) (e : X)
    (haxis : Exact p q (fun i => Nat.card (Fiber (rev (f i)) e))) (i : A)
    (hi : Nat.card (Fiber (rev (f i)) e) = p^2) :
    ∃ z : X, f i z z = z ∧ middle (f i) z := by
  let _ : Nonempty X := ⟨e⟩
  apply has_identity_cell (h.1 i) (hb i)
  apply large_kernel h hb e (by nlinarith : 0 < p^2)
    (by rw [Nat.card_eq_fintype_card,hn]; ring) (ge_of_eq haxis.1)
    (D := (p-1)*(p-17)) _ _ hi
  · rw [hn,hm,haxis.2]
    zify [hp,show 1 ≤ p by omega] at hq ⊢
    linarith only [congrArg (fun z : ℤ => z * ((p:ℤ)^2+2*p-3)) hq]
  · have h0 : (17 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    zify [hp,show 1 ≤ p by omega] at hq ⊢
    linarith only [h0,hq]

/-- These conclusions hold for arbitrary associative laws on an arbitrary carrier
of order p⁴ attaining the bound, whether or not the laws are given by coordinates. -/
theorem rigidity (hp : Nat.Prime p) (hl : 17 ≤ p) (hq : q + 2*p = p^2 + 6)
    (hn : Fintype.card X = p^4) (hm : Fintype.card A = 3*q)
    (h : Family f) (e : X) :
    Exact p q (fun i => Nat.card (Fiber (f i) e)) ∧
    Exact p q (fun i => Nat.card (Fiber (rev (f i)) e)) ∧
    Exact p q (fun i => Nat.card (Intersection (f i) e)) ∧
    ∀ i, (Nat.card (Fiber (f i) e) = p^2 ∧ Nat.card (Fiber (rev (f i)) e) = p ∧
        Nat.card (Intersection (f i) e) = p ∧ Rectangular (f i)) ∨
      (Nat.card (Fiber (f i) e) = p ∧ Nat.card (Fiber (rev (f i)) e) = p^2 ∧
        Nat.card (Intersection (f i) e) = p ∧ Rectangular (f i)) ∨
      (Nat.card (Fiber (f i) e) = p ∧ Nat.card (Fiber (rev (f i)) e) = p ∧
        Nat.card (Intersection (f i) e) = p^2) := by
  have hb := balanced h (by nlinarith)
  have hN : Nat.card X = p^4 := Nat.card_eq_fintype_card.trans hn
  obtain ⟨z,hz⟩ := Fourth.base hp hN h hb
  have ha : (∑ i, Nat.card (Fiber (f i) e)) + 1 ≤ p^4 + Fintype.card A := by
    rw [← hn]
    exact collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
  have ht : (∑ i, Nat.card (Fiber (rev (f i)) e)) + 1 ≤ p^4 + Fintype.card A := by
    rw [← hn]
    exact collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
  have hc : (∑ i, Nat.card (Intersection (f i) e)) + 1 ≤ p^4 + Fintype.card A := by
    rw [← hn]
    have hs (i : A) : Nat.card (Intersection (f i) e) ≤ Nat.card (CenterAt (f i) z) :=
      le_trans (Profile.intersection_constant (h.1 i) (hb i) e z).le (hz i)
    exact le_trans (Nat.add_le_add_right (sum_le_sum (s := univ) (fun i _ => hs i)) 1)
      (collision h z (fun x => (x,z)) (fun x => (z,x)) (fun _ he => (Prod.mk.inj he).1))
  obtain ⟨a,b,c,shape⟩ := restriction hp hl hq hm _ _ _
    (fun i => (triple_factor (h.1 i) (hb i) e).trans hN) ha ht hc
  refine ⟨a,b,c,fun i => ?_⟩
  have chart (x) (hx : f i x x = x) (mid : middle (f i) x) : Rectangular (f i) := by
    obtain ⟨grp,d,hd⟩ := coordinates (h.1 i) (hb i) x hx mid
    exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,grp,d,hd⟩
  rcases shape i with ⟨u,v,w⟩|⟨u,v,w⟩|rest
  · have hr : Family (fun i => rev (f i)) :=
      ⟨fun j => Assoc.rev_op (h.1 j),fun j k ne => (h.2 j k ne).rev⟩
    obtain ⟨x,hx,mid⟩ := rigid_axis hl hq hn hm hr (fun j => Balanced.rev_op (hb j)) e a i u
    refine Or.inl ⟨u,v,w,chart x hx ?_⟩
    intro y z'
    exact (h.1 i y x z').trans (mid z' y)
  · obtain ⟨x,hx,mid⟩ := rigid_axis hl hq hn hm h hb e b i v
    exact Or.inr (Or.inl ⟨u,v,w,chart x hx mid⟩)
  · exact Or.inr (Or.inr rest)

end Orth.Dense

