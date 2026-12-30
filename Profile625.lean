import Maximum625
import OrthAtlas

/-! Necessary parameter restrictions for all order-625 maximizers. -/

namespace Orth

open Finset OrthCost

namespace Five

variable {A : Type*} [Fintype A]

abbrev Regular (a b c : ℕ) : Prop :=
  (a = 25 ∧ b = 5 ∧ c = 5) ∨ (a = 5 ∧ b = 25 ∧ c = 5) ∨ (a = 5 ∧ b = 5 ∧ c = 25)

abbrev Exceptional (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 25 ∧ c = 25) ∨ (a = 25 ∧ b = 1 ∧ c = 25) ∨ (a = 25 ∧ b = 25 ∧ c = 1)

/-- Of the exponent triples summing to four, those with a coordinate
at least three have cost at least 131. -/
private theorem choices {a b c : ℕ} (ht : a*b*c = 625) :
    Regular a b c ∨ Exceptional a b c ∨ 131 ≤ a+b+c := by
  have dvd (x : ℕ) (h : x ∣ 625) : ∃ i : Fin 5, x = 5^i.val := by
    obtain ⟨i,hi,hpow⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
      (show x ∣ 5^4 from h)
    exact ⟨⟨i,by omega⟩,hpow⟩
  obtain ⟨i,hi⟩ := dvd a ⟨b*c,by rw [← mul_assoc,ht]⟩
  obtain ⟨j,hj⟩ := dvd b ⟨a*c,by rw [← mul_assoc,mul_comm b,ht]⟩
  obtain ⟨k,hk⟩ := dvd c ⟨a*b,by rw [mul_comm,ht]⟩
  rw [hi,hj,hk] at ht ⊢
  exact (show ∀ i j k : Fin 5, 5^i.val * 5^j.val * 5^k.val = 625 →
    Regular (5^i.val) (5^j.val) (5^k.val) ∨ Exceptional (5^i.val) (5^j.val) (5^k.val) ∨
      131 ≤ 5^i.val + 5^j.val + 5^k.val by decide) i j k ht

/-- 131 + 56 * 35 exceeds 3 * 681. -/
theorem shape (hm : Fintype.card A = 57) (a b c : A → ℕ)
    (prod : ∀ i, a i * b i * c i = 625)
    (ha : (∑ i, a i) ≤ 681) (hb : (∑ i, b i) ≤ 681) (hc : (∑ i, c i) ≤ 681) (j : A) :
    Regular (a j) (b j) (c j) ∨ Exceptional (a j) (b j) (c j) := by
  classical
  rcases choices (prod j) with h | h | h
  · exact .inl h
  · exact .inr h
  have hmin (i : A) : 35 + (if j = i then 96 else 0) ≤ a i + b i + c i := by
    split
    · next he => subst i; exact h
    · have hi := choices (prod i)
      unfold Regular Exceptional at hi
      omega
  have hs := sum_le_sum (s := univ) (fun i _ => hmin i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    Fintype.sum_ite_eq] at hs
  omega

private theorem count (P : A → Prop) [DecidablePred P] :
    (∑ i, if P i then 1 else 0) = Nat.card {i // P i} := by
  classical
  rw [sum_boole,Nat.cast_id,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem coordinate (hm : Fintype.card A = 57) (w : A → ℕ)
    (hw : ∀ i, w i = 1 ∨ w i = 5 ∨ w i = 25) :
    (∑ i, w i) + Nat.card {i // w i = 1} * 4 =
      285 + Nat.card {i // w i = 25} * 20 := by
  have he (i : A) :
      w i + (if w i = 1 then 1 else 0)*4 = 5 + (if w i = 25 then 1 else 0)*20 := by
    have hi := hw i
    split_ifs <;> omega
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,count,count,sum_const,
    card_univ,smul_eq_mul,hm] at hs
  exact hs

def Axis (w : A → ℕ) : Prop :=
  ((∑ i, w i) = 665 ∧ Nat.card {i // w i = 25} = 19 ∧ Nat.card {i // w i = 1} = 0) ∨
  ((∑ i, w i) = 681 ∧ Nat.card {i // w i = 25} = 20 ∧ Nat.card {i // w i = 1} = 1)

structure Constraints (a b c : A → ℕ) : Prop where
  shapes : ∀ i, Regular (a i) (b i) (c i) ∨ Exceptional (a i) (b i) (c i)
  exceptions : Nat.card {i // Exceptional (a i) (b i) (c i)} ≤ 3
  axes : Axis a ∧ Axis b ∧ Axis c

theorem constraints (hm : Fintype.card A = 57) (a b c : A → ℕ)
    (prod : ∀ i, a i * b i * c i = 625)
    (ha : (∑ i, a i) ≤ 681) (hb : (∑ i, b i) ≤ 681) (hc : (∑ i, c i) ≤ 681) :
    Constraints a b c := by
  have hh := shape hm a b c prod ha hb hc
  have contribution (i : A) :
      ((if a i = 1 then 1 else 0) + (if b i = 1 then 1 else 0) + (if c i = 1 then 1 else 0) =
        if Exceptional (a i) (b i) (c i) then 1 else 0) ∧
      (a i + b i + c i = 35 + (if Exceptional (a i) (b i) (c i) then 1 else 0)*16) := by
    rcases hh i with (⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩) | (⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩) <;>
      simp [Exceptional,u,v,w]
  have hz := sum_congr (s₁ := univ) rfl (fun i _ => (contribution i).1)
  rw [sum_add_distrib,sum_add_distrib,count,count,count,count] at hz
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => (contribution i).2)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,count,
    sum_const,card_univ,smul_eq_mul,hm] at ht
  have ca := coordinate hm a (by intro i; have hi := hh i; unfold Regular Exceptional at hi; omega)
  have cb := coordinate hm b (by intro i; have hi := hh i; unfold Regular Exceptional at hi; omega)
  have cc := coordinate hm c (by intro i; have hi := hh i; unfold Regular Exceptional at hi; omega)
  refine ⟨hh,by omega,?_⟩
  unfold Axis
  omega

end Five

variable {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

/-- All size restrictions hold simultaneously at every diagonal point. -/
theorem order625_constraints (hn : Fintype.card X = 625) (hm : Fintype.card A = 57)
    (h : Family f) (e : X) :
    Five.Constraints (fun i => Nat.card (Fiber (f i) e))
      (fun i => Nat.card (Fiber (rev (f i)) e)) (fun i => Nat.card (Intersection (f i) e)) := by
  have hb : ∀ i, Balanced (f i) := balanced h (by omega)
  have hN : Nat.card X = 625 := Nat.card_eq_fintype_card.trans hn
  obtain ⟨z,hz⟩ := Fourth.base (by decide : Nat.Prime 5) hN h hb
  refine Five.constraints hm _ _ _
    (fun i => (triple_factor (h.1 i) (hb i) e).trans hN) ?_ ?_ ?_
  · have ha : (∑ i, Nat.card (Fiber (f i) e)) + 1 ≤ Fintype.card X + Fintype.card A :=
      collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
    omega
  · have ht : (∑ i, Nat.card (Fiber (rev (f i)) e)) + 1 ≤ Fintype.card X + Fintype.card A :=
      collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
    omega
  · have hs (i : A) : Nat.card (Intersection (f i) e) ≤ Nat.card (CenterAt (f i) z) :=
      le_trans (Profile.intersection_constant (h.1 i) (hb i) e z).le (hz i)
    have hc : (∑ i, Nat.card (Intersection (f i) e)) + 1 ≤ Fintype.card X + Fintype.card A :=
      le_trans (Nat.add_le_add_right (sum_le_sum (s := univ) (fun i _ => hs i)) 1)
        (collision h z (fun x => (x,z)) (fun x => (z,x)) (fun _ he => (Prod.mk.inj he).1))
    omega

/-- The commuting counts are exactly the sizes of the local groups.
In particular saturation of the third axis implies that every pair
of distinct points commutes in some operation of the family. -/
theorem order625_center (hn : Fintype.card X = 625) (hm : Fintype.card A = 57)
    (h : Family f) (e : X) (i : A) :
    Nat.card (CenterAt (f i) e) = Nat.card (Intersection (f i) e) := by
  have hb : Balanced (f i) := balanced h (by omega) i
  have hs := (order625_constraints hn hm h e).shapes i
  unfold Five.Regular Five.Exceptional at hs
  refine le_antisymm (Profile.center_le (h.1 i) hb e) ?_
  by_cases h₁ : Nat.card (Intersection (f i) e) = 1
  · rw [h₁]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  have ht := intersection_center (h.1 i) hb e (by decide : Nat.Prime 5) (by omega)
  omega

theorem order625_classification (hn : Fintype.card X = 625) (hm : Fintype.card A = 57) :
    Family f ↔ Presented f := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact classification (by omega) f

end Orth

