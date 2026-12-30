import OrthDiv

/-!
For order p⁴, the three collision budgets imply
m + p ⌈m/3⌉ ≤ p³ + p² + p + 1 for a family of m operations.
Use the line through (1,p), (2,p²) as a lower bound for p^d at
nonnegative integer d. This preserves the rounding of the three budgets.
-/

namespace Orth

open OrthCost Finset

namespace Fourth

variable {X A : Type*} [Fintype X] [Fintype A] {p : ℕ} {f : A → Op X}

/-- The line through the first two positive powers bounds all integer
powers from below. Everything is written without subtraction. -/
private theorem power_line (hp : Nat.Prime p) (d : ℕ) :
    2*p + p^2*d ≤ p^d + p^2 + p*d := by
  have hp2 := hp.two_le
  cases d with
  | zero => simp; nlinarith
  | succ d =>
    induction d with
    | zero => simp; nlinarith
    | succ d ih =>
      have h : p ≤ p^(d+1) := by
        simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos (show 1 ≤ d+1 by omega))
      have h1 : p-1+1 = p := by omega
      have hmul := Nat.mul_le_mul_right (p-1) h
      rw [pow_succ p (d+1)]
      nlinarith [congrArg (· * p) h1,congrArg (· * p^(d+1)) h1]

private theorem axis (hp : Nat.Prime p) (d : A → ℕ)
    (h : (∑ i, p^(d i)) + 1 ≤ p^4 + Fintype.card A) :
    Fintype.card A + p*(∑ i, d i) ≤ (p^3+p^2+p+1) + p*Fintype.card A := by
  have tot := sum_le_sum (s := univ) (fun i _ => power_line hp (d i))
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at tot
  have hp2 := hp.two_le
  have h1 : p-1+1 = p := by omega
  by_contra! bad
  have gt := Nat.mul_lt_mul_of_pos_left bad (show 0 < p-1 by omega)
  linarith only [gt,h,tot,congrArg (· * (Fintype.card A + p*(∑ i, d i))) h1,
    congrArg (· * ((p^3+p^2+p+1) + p*Fintype.card A)) h1]

/-- At least one of the three coordinates carries at least ⌈4m/3⌉
of the total 4m exponents. -/
theorem budgets (hp : Nat.Prime p) (a b c : A → ℕ)
    (ht : ∀ i, a i * b i * c i = p^4)
    (ha : (∑ i, a i) + 1 ≤ p^4 + Fintype.card A)
    (hb : (∑ i, b i) + 1 ≤ p^4 + Fintype.card A)
    (hc : (∑ i, c i) + 1 ≤ p^4 + Fintype.card A) :
    Fintype.card A + p*((Fintype.card A+2)/3) ≤ p^3+p^2+p+1 := by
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
  have big : Fintype.card A + (Fintype.card A+2)/3 ≤ ∑ i, x i ∨
      Fintype.card A + (Fintype.card A+2)/3 ≤ ∑ i, y i ∨
      Fintype.card A + (Fintype.card A+2)/3 ≤ ∑ i, z i := by omega
  have finish (w : A → ℕ) (hw : (∑ i, p^(w i)) + 1 ≤ p^4 + Fintype.card A)
      (hbig : Fintype.card A + (Fintype.card A+2)/3 ≤ ∑ i, w i) :
      Fintype.card A + p*((Fintype.card A+2)/3) ≤ p^3+p^2+p+1 := by
    have hle := axis hp w hw
    have hmul := Nat.mul_le_mul_left p hbig
    rw [mul_add] at hmul
    omega
  rcases big with h | h | h
  · exact finish x (by simpa only [hx] using ha) h
  · exact finish y (by simpa only [hy] using hb) h
  · exact finish z (by simpa only [hz] using hc) h

private theorem at_idempotent {g : Op X} (ha : Assoc g) {e : X} (he : g e e = e) :
    Nat.card (Intersection g e) ≤ Nat.card (CenterAt g e) := by
  have commute (x : Intersection g e) : g x.val e = g e x.val := by
    have hl : g e x.val = x.val := by
      obtain ⟨u,hu⟩ := x.property.1
      rw [← hu,← ha,he]
    obtain ⟨v,hv⟩ := x.property.2
    change g v e = x.val at hv
    rw [hl,← hv,ha,he]
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val,commute x⟩)
    (fun _ _ heq => Subtype.ext (congrArg (fun y : CenterAt g e => y.val) heq))

private theorem small_group {g : Op X} (hp : Nat.Prime p) (hn : Nat.card X = p^4)
    (ha : Assoc g) (hb : Balanced g) (e : X)
    (hs : Nat.card (Intersection g e) ≤ p^2) :
    Nat.card (Intersection g e) ≤ Nat.card (CenterAt g e) := by
  have hd : Nat.card (Intersection g e) ∣ p^4 :=
    ⟨_,((triple_factor ha hb e).trans hn).symm.trans (mul_comm _ _)⟩
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hd2 : d ≤ 2 := by
    by_contra! h
    exact (Nat.pow_lt_pow_right hp.one_lt h).not_ge (hd ▸ hs)
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [hd,pow_zero]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  · rw [pow_one] at hd
    exact (min_eq_left hs) ▸ intersection_center ha hb e hp (.inl hd)
  · exact (min_eq_left hs) ▸ intersection_center ha hb e hp (.inr (.inl hd))

/-- The common-idempotent formula permits at most one intersection
larger than p². Use an idempotent of that operation as the base point. -/
theorem base (hp : Nat.Prime p) (hn : Nat.card X = p^4)
    (h : Family f) (hb : ∀ i, Balanced (f i)) :
    ∃ e : X, ∀ i, Nat.card (Intersection (f i) e) ≤ Nat.card (CenterAt (f i) e) := by
  obtain ⟨x⟩ := Finite.card_pos_iff.mp (show 0 < Nat.card X by rw [hn]; exact Nat.pow_pos hp.pos)
  by_cases hlarge : ∃ i, p^2 < Nat.card (Intersection (f i) x)
  · obtain ⟨i,hi⟩ := hlarge
    have hx : x ∈ Row (f i) (f i x x) := by
      rw [row_eq (h.1 i) (hb i) (x := x) ⟨x,rfl⟩]
      exact self_mem (h.1 i) (hb i) x
    obtain ⟨y,hy⟩ := hx
    let e := f i x y
    have hxe : f i x e = x := (h.1 i x x y).symm.trans hy
    have he : f i e e = e := by
      apply cancel (h.1 i) (hb i) x x (next_in (h.1 i) (hb i) ⟨y,rfl⟩ e) ⟨y,rfl⟩
      rw [← h.1,hxe]
      exact hxe
    refine ⟨e,fun j => ?_⟩
    by_cases hij : i = j
    · subst j
      exact at_idempotent (h.1 i) he
    apply small_group hp hn (h.1 j) (hb j) e
    rw [Profile.intersection_constant (h.1 j) (hb j) e x]
    by_contra! hj
    have hbound := Nat.le_of_dvd (Nat.pow_pos hp.pos (n := 4))
      (show Nat.card (Intersection (f i) x) * Nat.card (Intersection (f j) x) ∣ p^4 from
        ⟨_,((common (h.1 i) (h.1 j) (h.2 i j hij) x).trans hn).symm⟩)
    have hgt := Nat.mul_lt_mul_of_lt_of_lt hi hj
    rw [show p^2*p^2 = p^4 by ring] at hgt
    exact hgt.not_ge hbound
  · exact ⟨x,fun i => small_group hp hn (h.1 i) (hb i) x
      (le_of_not_gt (fun hi => hlarge ⟨i,hi⟩))⟩

end Fourth

variable {X A : Type*} [Fintype X] [Fintype A] {p : ℕ} {f : A → Op X}

/-- The rounded upper bound at every prime fourth power. -/
theorem fourth_upper (hp : Nat.Prime p) (hn : Fintype.card X = p^4) (h : Family f) :
    Fintype.card A + p*((Fintype.card A+2)/3) ≤ p^3+p^2+p+1 := by
  by_cases hm : 1 < Fintype.card A
  · have hN : Nat.card X = p^4 := Nat.card_eq_fintype_card.trans hn
    have hb : ∀ i, Balanced (f i) := balanced h hm
    obtain ⟨e,he⟩ := Fourth.base hp hN h hb
    refine Fourth.budgets hp (fun i => Nat.card (Fiber (f i) e))
      (fun i => Nat.card (Fiber (rev (f i)) e)) (fun i => Nat.card (Intersection (f i) e))
      (fun i => (triple_factor (h.1 i) (hb i) e).trans hN) ?_ ?_ ?_
    · rw [← hn]
      exact collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
    · rw [← hn]
      exact collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
    · rw [← hn]
      exact le_trans (Nat.add_le_add_right (sum_le_sum (s := univ) (fun i _ => he i)) 1)
        (collision h e (fun x => (x,e)) (fun x => (e,x)) (fun _ he => (Prod.mk.inj he).1))
  have hle := Nat.mul_le_mul_left p (show (Fintype.card A+2)/3 ≤ 1 by omega)
  rw [mul_one] at hle
  omega

theorem sixteen_upper (hn : Fintype.card X = 16) (h : Family f) : Fintype.card A ≤ 9 := by
  have hu := fourth_upper (by decide : Nat.Prime 2) hn h
  omega

end Orth
