import OrthFourth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The weighted local inequality uses the mean commuting count of a
group of order p³. The separate unweighted inequality is used only once
saturation has ruled out nonconstant commuting counts. -/
namespace Orth.Six

def charge (p h : ℕ) : ℕ := if h = p^3 then p^2+p-1 else h

variable {p a b h : ℕ}

private theorem powers (hp : Nat.Prime p) (he : a*b*h = p^6) :
    ∃ i j k : ℕ, i+j+k = 6 ∧ a = p^i ∧ b = p^j ∧ h = p^k := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp
    (show a ∣ p^6 from ⟨b*h,by rw [← mul_assoc,he]⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp
    (show b ∣ p^6 from ⟨a*h,by rw [← mul_assoc,mul_comm b,he]⟩)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp
    (show h ∣ p^6 from ⟨a*b,by rw [mul_comm,he]⟩)
  refine ⟨i,j,k,?_,hi,hj,hk⟩
  apply (pow_right_strictMono₀ hp.one_lt).injective
  dsimp only
  rw [pow_add,pow_add,← hi,← hj,← hk,he]

private theorem large (hp : Nat.Prime p) (hh : p^3 < h) : (p+2)*p^2 < p*charge p h := by
  rw [charge,ite_eq_right hh.ne']
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hp.two_le
  have ht := Nat.mul_lt_mul_of_pos_left hh hp.pos
  apply lt_of_le_of_lt _ ht
  rw [hx]
  ring_nf
  omega

set_option maxHeartbeats 800000 in
theorem weighted (hp : Nat.Prime p) (he : a*b*h = p^6) :
    (p+2)*p^2 ≤ a+b+p*charge p h := by
  by_cases hlo : p^3 < h
  · exact le_trans (large hp hlo).le (Nat.le_add_left _ _)
  obtain ⟨i,j,k,hs,rfl,rfl,rfl⟩ := powers hp he
  have hmk : k ≤ 3 := le_of_not_gt fun hg => hlo (Nat.pow_lt_pow_right hp.one_lt hg)
  simp only [charge, (pow_right_strictMono₀ hp.one_lt).injective.eq_iff]
  have hq : p^2+p-1 + 1 = p^2+p := Nat.sub_add_cancel (by have := hp.pos; omega)
  have hi : i ≤ 6 := by omega
  have hq' := congrArg (p * ·) hq
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hp.two_le
  have hj : j = 6 - i - k := by omega
  rw [hj]
  rw [hx] at hq' ⊢
  interval_cases k <;> norm_num only [ite_false, ite_true] <;>
    interval_cases i <;> first | omega | (norm_num only; ring_nf at hq' ⊢; omega)

theorem weighted_small (hp : Nat.Prime p)
    (he : a+b+p*charge p h = (p+2)*p^2) : h ≤ p^3 := by
  by_contra! hh
  have := large hp hh
  omega

set_option maxHeartbeats 1200000 in
theorem ordinary (hp : Nat.Prime p) (he : a*b*h = p^6) :
    3*p^2 ≤ a+b+h ∧ (a+b+h = 3*p^2 → a=p^2 ∧ b=p^2 ∧ h=p^2) := by
  obtain ⟨i,j,k,hs,rfl,rfl,rfl⟩ := powers hp he
  have hi : i ≤ 6 := by omega
  have hk : k ≤ 6 := by omega
  have hj : j = 6 - i - k := by omega
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hp.two_le
  rw [hj,hx]
  interval_cases k <;> interval_cases i <;>
    first | omega | (norm_num only; ring_nf; first | omega | simp)

end Orth.Six

