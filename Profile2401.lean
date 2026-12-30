import Maximum2401

/-! Equality forces direct rectangular group charts, and determines how often each profile occurs. -/
namespace Orth
open OrthCost Finset
variable {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

namespace Seven
abbrev Regular (a b c : ℕ) : Prop :=
  (a = 49 ∧ b = 7 ∧ c = 7) ∨ (a = 7 ∧ b = 49 ∧ c = 7) ∨ (a = 7 ∧ b = 7 ∧ c = 49)

abbrev Exceptional (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 49 ∧ c = 49) ∨ (a = 49 ∧ b = 1 ∧ c = 49) ∨ (a = 49 ∧ b = 49 ∧ c = 1)

/-- Of the exponent triples summing to four, those with a coordinate
at least three have cost at least 351. -/
private theorem choices {a b c : ℕ} (ht : a*b*c = 2401) :
    Regular a b c ∨ Exceptional a b c ∨ 351 ≤ a+b+c := by
  have dvd (x : ℕ) (h : x ∣ 2401) : ∃ i : Fin 5, x = 7^i.val := by
    obtain ⟨i,hi,hpow⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
      (show x ∣ 7^4 from h)
    exact ⟨⟨i,by omega⟩,hpow⟩
  obtain ⟨i,hi⟩ := dvd a ⟨b*c,by rw [← mul_assoc,ht]⟩
  obtain ⟨j,hj⟩ := dvd b ⟨a*c,by rw [← mul_assoc,mul_comm b,ht]⟩
  obtain ⟨k,hk⟩ := dvd c ⟨a*b,by rw [mul_comm,ht]⟩
  rw [hi,hj,hk] at ht ⊢
  exact (show ∀ i j k : Fin 5, 7^i.val * 7^j.val * 7^k.val = 2401 →
    Regular (7^i.val) (7^j.val) (7^k.val) ∨ Exceptional (7^i.val) (7^j.val) (7^k.val) ∨
      351 ≤ 7^i.val + 7^j.val + 7^k.val by decide) i j k ht


private theorem profile {a b c : ℕ} (h : a*b*c = 2401) (hs : a+b+c ≤ 63) : Regular a b c := by
  have ht := choices h
  unfold Regular Exceptional at *
  omega

private theorem low {a b c : ℕ} (h : a*b*c = 2401) : 63 ≤ a+b+c := by
  have ht := choices h
  unfold Regular Exceptional at ht
  omega

/-- Only the intersection count needs a special base point. The sum
then transports to every point by constancy of intersection size. -/
private theorem budgets (hn : Fintype.card X = 2401) (hm : Fintype.card A = 120)
    (h : Family f) (e : X) :
    (∑ i, Nat.card (Fiber (f i) e)) ≤ 2520 ∧
    (∑ i, Nat.card (Fiber (rev (f i)) e)) ≤ 2520 ∧
    (∑ i, Nat.card (Intersection (f i) e)) ≤ 2520 := by
  have hb : ∀ i, Balanced (f i) := balanced h (by omega)
  obtain ⟨z,hz⟩ := Fourth.base (by decide : Nat.Prime 7)
    (show Nat.card X = 7^4 from Nat.card_eq_fintype_card.trans hn) h hb
  have ha : (∑ i, Nat.card (Fiber (f i) e)) + 1 ≤ Fintype.card X + Fintype.card A :=
    collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
  have hb' : (∑ i, Nat.card (Fiber (rev (f i)) e)) + 1 ≤ Fintype.card X + Fintype.card A :=
    collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
  have hc : (∑ i, Nat.card (Intersection (f i) e)) + 1 ≤ Fintype.card X + Fintype.card A := by
    have hs (i : A) : Nat.card (Intersection (f i) e) ≤ Nat.card (CenterAt (f i) z) :=
      le_trans (Profile.intersection_constant (h.1 i) (hb i) e z).le (hz i)
    exact le_trans (Nat.add_le_add_right (sum_le_sum (s := univ) (fun i _ => hs i)) 1)
      (collision h z (fun x => (x,z)) (fun x => (z,x)) (fun _ he => (Prod.mk.inj he).1))
  omega

private theorem sums (hn : Fintype.card X = 2401) (hm : Fintype.card A = 120)
    (h : Family f) (e : X) :
    (∑ i, Nat.card (Fiber (f i) e)) = 2520 ∧
    (∑ i, Nat.card (Fiber (rev (f i)) e)) = 2520 ∧
    (∑ i, Nat.card (Intersection (f i) e)) = 2520 := by
  obtain ⟨ha,hb,hc⟩ := budgets hn hm h e
  have hN : Nat.card X = 2401 := Nat.card_eq_fintype_card.trans hn
  have ht := sum_le_sum (s := univ) (fun i _ =>
    low ((triple_factor (h.1 i) (balanced h (by omega) i) e).trans hN))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at ht
  omega

end Seven

theorem order2401_profile (hn : Fintype.card X = 2401) (hm : Fintype.card A = 120)
    (h : Family f) (i : A) (e : X) :
    (Nat.card (Fiber (f i) e) = 49 ∧ Nat.card (Fiber (rev (f i)) e) = 7 ∧
      Nat.card (Intersection (f i) e) = 7) ∨
    (Nat.card (Fiber (f i) e) = 7 ∧ Nat.card (Fiber (rev (f i)) e) = 49 ∧
      Nat.card (Intersection (f i) e) = 7) ∨
    (Nat.card (Fiber (f i) e) = 7 ∧ Nat.card (Fiber (rev (f i)) e) = 7 ∧
      Nat.card (Intersection (f i) e) = 49) := by
  have hN : Nat.card X = 2401 := Nat.card_eq_fintype_card.trans hn
  have prod (j : A) := (triple_factor (h.1 j) (balanced h (by omega) j) e).trans hN
  apply Seven.profile (prod i)
  by_contra! bad
  have ht := sum_lt_sum (s := univ) (fun j _ => Seven.low (prod j))
    ⟨i,mem_univ _,bad⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at ht
  obtain ⟨ha,hb,hc⟩ := Seven.sums hn hm h e
  omega

theorem order2401_extremal (hn : Fintype.card X = 2401) (hm : Fintype.card A = 120)
    (h : Family f) : Tight f 63 ∧ Rigid f := by
  have hb : ∀ i, Balanced (f i) := balanced h (by omega)
  have hc (i : A) (e : X) : 63 ≤ cost (f i) e := by
    have hs := order2401_profile hn hm h i e
    have hle := intersection_center (h.1 i) (hb i) e (by decide : Nat.Prime 7) (by omega)
    change 63 ≤ Nat.card (Fiber (rev (f i)) e) + Nat.card (Fiber (f i) e) +
      Nat.card (CenterAt (f i) e)
    omega
  have ht : Fintype.card A * 63 + 3 = 3*(Fintype.card X + Fintype.card A) := by omega
  exact ⟨tight h hc ht,rigid h hb hc ht⟩

theorem order2401_classification (hN : Fintype.card X = 2401) (hm : Fintype.card A = 120) :
    Family f ↔ Described f := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact ⟨fun h => describe h (rectangular h (by omega) (order2401_extremal hN hm h).2),
    Described.family⟩

namespace Seven

private theorem count_large (hm : Fintype.card A = 120) (w : A → ℕ)
    (hw : ∀ i, w i = 7 ∨ w i = 49) (hs : (∑ i, w i) = 2520) :
    Nat.card {i // w i = 49} = 40 := by
  classical
  have he (i : A) : w i = 7 + (if w i = 49 then 1 else 0)*42 := by
    split <;> have hi := hw i <;> omega
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [hs,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_mul,sum_boole,Nat.cast_id,
    ← Fintype.card_subtype,hm,← Nat.card_eq_fintype_card] at ht
  omega

omit [Fintype X] [Fintype A] in
private theorem count_uniform (w : A → X → ℕ) (e : X)
    (hw : ∀ i x, w i x = w i e) :
    Nat.card {i // ∀ x, w i x = 49} = Nat.card {i // w i e = 49} := by
  exact Nat.card_congr
    { toFun := fun i => ⟨i.val,i.property e⟩
      invFun := fun i => ⟨i.val,fun x => (hw i.val x).trans i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Seven

theorem order2401_type_counts (hn : Fintype.card X = 2401) (hm : Fintype.card A = 120)
    (h : Family f) (e : X) :
    Nat.card {i // Nat.card (Fiber (f i) e) = 49} = 40 ∧
    Nat.card {i // Nat.card (Fiber (rev (f i)) e) = 49} = 40 ∧
    Nat.card {i // Nat.card (Intersection (f i) e) = 49} = 40 := by
  obtain ⟨ha,hb,hc⟩ := Seven.sums hn hm h e
  refine ⟨Seven.count_large hm (fun i => Nat.card (Fiber (f i) e)) ?_ ha,
    Seven.count_large hm (fun i => Nat.card (Fiber (rev (f i)) e)) ?_ hb,
    Seven.count_large hm (fun i => Nat.card (Intersection (f i) e)) ?_ hc⟩ <;>
      intro i <;> have hs := order2401_profile hn hm h i e <;> omega

/-- Each of the three global profiles occurs forty times. -/
theorem order2401_global_counts (hn : Fintype.card X = 2401) (hm : Fintype.card A = 120)
    (h : Family f) :
    Nat.card {i // ∀ e, Nat.card (Fiber (f i) e) = 49} = 40 ∧
    Nat.card {i // ∀ e, Nat.card (Fiber (rev (f i)) e) = 49} = 40 ∧
    Nat.card {i // ∀ e, Nat.card (Intersection (f i) e) = 49} = 40 := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have hb : ∀ i, Balanced (f i) := balanced h (by omega)
  obtain ⟨ha,hb',hc⟩ := order2401_type_counts hn hm h e
  exact ⟨(Seven.count_uniform (fun i x => Nat.card (Fiber (f i) x)) e
      (fun i x => Profile.fiber_constant (h.1 i) (hb i) x e)).trans ha,
    (Seven.count_uniform (fun i x => Nat.card (Fiber (rev (f i)) x)) e
      (fun i x => Profile.fiber_constant (Assoc.rev_op (h.1 i)) (hb i).rev_op x e)).trans hb',
    (Seven.count_uniform (fun i x => Nat.card (Intersection (f i) x)) e
      (fun i x => Profile.intersection_constant (h.1 i) (hb i) x e)).trans hc⟩

end Orth


