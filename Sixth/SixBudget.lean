import SixCost

/-! Aggregating three separate budgets. A weight p on commuting partners
offsets the lower cost of one translation for nonabelian groups of order p³. -/
namespace Orth.Six
open Finset

variable {p : ℕ} {A : Type*} [Fintype A] {a b h : A → ℕ}

structure Budget (p : ℕ) (a b h : A → ℕ) : Prop where
  factors (i : A) : a i*b i*h i = p^6
  fst : (∑ i, a i) + 1 ≤ p^6 + Fintype.card A
  snd : (∑ i, b i) + 1 ≤ p^6 + Fintype.card A
  thd : (∑ i, charge p (h i)) + 1 ≤ p^6 + Fintype.card A

theorem Budget.total (H : Budget p a b h) (hp : Nat.Prime p) :
    Fintype.card A*((p+2)*p^2) ≤ (∑ i,a i) + (∑ i,b i) + p*(∑ i,charge p (h i)) := by
  have ht := sum_le_sum (s := univ) (fun i _ => weighted hp (H.factors i))
  simpa only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum] using ht

theorem Budget.upper (H : Budget p a b h) (hp : Nat.Prime p) :
    Fintype.card A ≤ p^4+p^2+1 := by
  have ht := H.total hp
  have hf := H.fst
  have hs := H.snd
  have hc := Nat.mul_le_mul_left p H.thd
  have he : Fintype.card A*p^2 + 1 ≤ p^6 + Fintype.card A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p+2 by omega)
    linarith only [ht,hf,hs,hc]
  have hpos : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have hm : p^2 - 1 + 1 = p^2 := Nat.sub_add_cancel (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p^2 - 1 by omega)
  linarith only [he,congrArg (· * Fintype.card A) hm,congrArg (· * (p^4+p^2+1)) hm]

theorem Budget.saturated (H : Budget p a b h) (hp : Nat.Prime p)
    (hm : Fintype.card A = p^4+p^2+1) :
    (∑ i,a i) + 1 = p^6 + Fintype.card A ∧
    (∑ i,b i) + 1 = p^6 + Fintype.card A ∧
    (∑ i,charge p (h i)) + 1 = p^6 + Fintype.card A ∧
    ∀ i, h i ≤ p^3 := by
  have ht := H.total hp
  have hf := H.fst
  have hs := H.snd
  have hc := Nat.mul_le_mul_left p H.thd
  have eq : Fintype.card A*((p+2)*p^2) + (p+2) = (p+2)*(p^6 + Fintype.card A) := by
    rw [hm]
    ring
  have ht' : (∑ i,a i) + (∑ i,b i) + p*(∑ i,charge p (h i)) =
      Fintype.card A*((p+2)*p^2) := by linarith only [ht,hf,hs,hc,eq]
  refine ⟨by linarith only [ht,hf,hs,hc,eq],by linarith only [ht,hf,hs,hc,eq],?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hp.pos
    linarith only [ht,hf,hs,hc,eq]
  · intro i
    apply weighted_small (a := a i) (b := b i) hp
    by_contra hn
    have bad := sum_lt_sum (s := univ) (fun j _ => weighted hp (H.factors j))
      ⟨i,mem_univ _,lt_of_le_of_ne (weighted hp (H.factors i)) (Ne.symm hn)⟩
    simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum] at bad
    exact bad.ne ht'.symm

theorem Budget.profiles (H : Budget p a b h) (hp : Nat.Prime p)
    (hm : Fintype.card A = p^4+p^2+1) (hu : (∑ i,h i) + 1 ≤ p^6 + Fintype.card A)
    (i : A) : a i = p^2 ∧ b i = p^2 ∧ h i = p^2 := by
  apply (ordinary hp (H.factors i)).2
  by_contra hn
  have bound (j : A) := (ordinary hp (H.factors j)).1
  have bad := sum_lt_sum (s := univ) (fun j _ => bound j)
    ⟨i,mem_univ _,lt_of_le_of_ne (bound i) (Ne.symm hn)⟩
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib] at bad
  have eq : Fintype.card A*(3*p^2)+3=3*(p^6+Fintype.card A) := by rw [hm]; ring
  have hf := H.fst
  have hs := H.snd
  omega

end Orth.Six

