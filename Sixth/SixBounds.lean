import SixBudget
import SixGroup

/-! Upper bound at all prime sixth powers, allowing nonabelian local groups. -/
namespace Orth.Six
open Finset OrthCost

variable {p : ℕ} {X A : Type*} [Fintype X] [Fintype A]
  {g : Op X} {f : A → Op X}

noncomputable def L (f : A → Op X) (e : X) (i : A) := Nat.card (Fiber (f i) e)
noncomputable def R (f : A → Op X) (e : X) (i : A) := Nat.card (Fiber (rev (f i)) e)
noncomputable def H (f : A → Op X) (e : X) (i : A) := Nat.card (Intersection (f i) e)
noncomputable def C (f : A → Op X) (e : X) (i : A) := Nat.card (CenterAt (f i) e)

omit [Fintype A] in
private theorem small (hp : Nat.Prime p) (hn : Nat.card X = p^6)
    (ha : Assoc g) (hb : Balanced g) (e : X) (hl : Nat.card (Intersection g e) < p^3) :
    charge p (Nat.card (Intersection g e)) ≤ Nat.card (CenterAt g e) := by
  rw [charge,ite_eq_right hl.ne]
  have hdiv : Nat.card (Intersection g e) ∣ p^6 :=
    ⟨_,((triple_factor ha hb e).trans hn).symm.trans (mul_comm _ _)⟩
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hd2 : d < 3 := by
    rw [hd] at hl
    exact (pow_right_strictMono₀ hp.one_lt).lt_iff_lt.mp hl
  have hdle : Nat.card (Intersection g e) ≤ p^2 := by
    rw [hd]; exact Nat.pow_le_pow_right hp.pos (by omega)
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl | rfl | rfl
  · rw [hd,pow_zero]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  · rw [pow_one] at hd
    exact (min_eq_left hdle) ▸ intersection_center ha hb e hp (.inl hd)
  · exact (min_eq_left hdle) ▸ intersection_center ha hb e hp (.inr (.inl hd))

omit [Fintype A] in
private theorem exceptional (ha : Assoc g) (hb : Balanced g) (x : X) :
    ∃ e, Nat.card (Intersection g x) ≤ Nat.card (CenterAt g e) := by
  have hx : x ∈ Row g (g x x) := by
    rw [row_eq ha hb (x := x) ⟨x,rfl⟩]
    exact self_mem ha hb x
  obtain ⟨y,hy⟩ := hx
  let e := g x y
  have hxe : g x e = x := (ha x x y).symm.trans hy
  have he : g e e = e := by
    apply cancel ha hb x x (next_in ha hb ⟨y,rfl⟩ e) ⟨y,rfl⟩
    rw [← ha,hxe]
    exact hxe
  refine ⟨e,?_⟩
  rw [Profile.intersection_constant ha hb x e]
  have commute (u : Intersection g e) : g u.val e = g e u.val := by
    have hl : g e u.val = u.val := by
      obtain ⟨v,hv⟩ := u.property.1
      rw [← hv,← ha,he]
    obtain ⟨v,hv⟩ := u.property.2
    change g v e = u.val at hv
    rw [hl,← hv,ha,he]
  exact Nat.card_le_card_of_injective (fun u => ⟨u.val,commute u⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun v : CenterAt g e => v.val) h))

theorem collision_C (hf : Family f) (e : X) :
    (∑ i,C f e i) + 1 ≤ Fintype.card X + Fintype.card A :=
  collision hf e (fun x => (x,e)) (fun x => (e,x)) (fun _ h => (Prod.mk.inj h).1)

theorem aggregate (hp : Nat.Prime p) (hn : Nat.card X = p^6)
    (hf : Family f) (hb : ∀ i, Balanced (f i)) (e : X) (hl : ∀ i,H f e i ≤ p^3) :
    Fintype.card X * (∑ i,charge p (H f e i)) ≤ ∑ x, ∑ i,C f x i := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rcases (hl i).eq_or_lt with h|h
  · rw [charge,ite_eq_left h]
    exact cubic_average hp (hf.1 i) (hb i) e h
  · rw [← smul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun x _ => ?_
    unfold H at h ⊢
    rw [Profile.intersection_constant (hf.1 i) (hb i) e x] at h ⊢
    exact small hp hn (hf.1 i) (hb i) x h

theorem bounds (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hf : Family f) (hb : ∀ i, Balanced (f i)) (e : X) :
    Budget p (L f e) (R f e) (H f e) := by
  have hn' := (Nat.card_eq_fintype_card (α := X)).trans hn
  refine ⟨fun i => (triple_factor (hf.1 i) (hb i) e).trans hn',?_,?_,?_⟩
  · rw [← hn]
    exact collision hf e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
  · rw [← hn]
    exact collision hf e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
  · rw [← hn]
    by_cases hl : ∀ i,H f e i ≤ p^3
    · have h1 := aggregate hp hn' hf hb e hl
      have h2 := sum_le_sum (s := univ) (fun x _ => collision_C hf x)
      simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at h2
      apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card X by rw [hn]; exact pow_pos hp.pos _)
      rw [mul_add,mul_one,mul_add]
      exact le_trans (Nat.add_le_add_right h1 _) h2
    · push Not at hl
      obtain ⟨i,hi⟩ := hl
      obtain ⟨u,hu⟩ := exceptional (hf.1 i) (hb i) e
      refine le_trans (Nat.add_le_add_right (sum_le_sum fun j _ => ?_) _) (collision_C hf u)
      by_cases hij : i=j
      · subst j
        rw [charge,ite_eq_right hi.ne']
        exact hu
      have hj : H f e j < p^3 := by
        by_contra! hfalse
        have ht : H f e i * H f e j ∣ p^6 :=
          ⟨_,((common (hf.1 i) (hf.1 j) (hf.2 i j hij) e).trans hn').symm⟩
        have gt := Nat.mul_lt_mul_of_lt_of_le hi hfalse (lt_of_lt_of_le (pow_pos hp.pos _) hfalse)
        rw [show p^3*p^3=p^6 by ring] at gt
        exact gt.not_ge (Nat.le_of_dvd (pow_pos hp.pos _) ht)
      unfold H at hj ⊢
      rw [Profile.intersection_constant (hf.1 j) (hb j) e u] at hj ⊢
      exact small hp hn' (hf.1 j) (hb j) u hj

/-- No commutativity, linearity or prescribed operation profiles. -/
theorem upper (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hf : Family f) : Fintype.card A ≤ p^4+p^2+1 := by
  by_cases hm : 1 < Fintype.card A
  · obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by
      rw [hn]; exact pow_pos hp.pos _)
    exact (bounds hp hn hf (balanced hf hm) e).upper hp
  omega

end Orth.Six

