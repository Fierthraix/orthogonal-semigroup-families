import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scalar choices for the three matrix systems over primes congruent to three modulo four. -/
namespace Orth.AsymParameters

variable {p : ℕ} [Fact p.Prime]

private theorem neg_sq {F : Type*} [Field F] (h : ¬ IsSquare (-1 : F)) {x : F}
    (hx : x ≠ 0) : ¬ IsSquare (-(x ^ 2)) := by
  rintro ⟨a, ha⟩
  apply h
  refine ⟨a / x, ?_⟩
  rw [div_mul_div_comm, ← ha, ← pow_two]
  field_simp

private theorem one_sq {F : Type*} [Field F] (h : ¬ IsSquare (-1 : F)) (x : F) :
    1 + x ^ 2 ≠ 0 := by
  intro e
  apply h
  exact ⟨x, by rw [← pow_two]; linear_combination -e⟩

/-- Write -1 as the sum of two squares. Both summands are nonzero,
and 1 + z² equals the negative of the second square. The denominator
1 + (2z)² cannot vanish for the same reason. -/
theorem exists_parameter (hp : p % 4 = 3) :
    ∃ t : ZMod p, t ≠ 0 ∧ 1 + 2*t ≠ 0 ∧ ¬ IsSquare (2*t*(1+2*t)) ∧
      ¬ IsSquare ((1+t)^2 - (1+2*t)^2) := by
  have h : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr hp
  have two : (2 : ZMod p) ≠ 0 := by
    simpa only [one_pow, one_add_one_eq_two] using one_sq h 1
  obtain ⟨z,w,hw⟩ := ZMod.sq_add_sq p (-1)
  have zw : z ≠ 0 := by
    intro e
    apply one_sq h w
    rw [e, zero_pow (by decide : 2 ≠ 0),zero_add] at hw
    rw [hw,add_neg_cancel]
  have ww : w ≠ 0 := by
    intro e
    apply one_sq h z
    rw [e,zero_pow (by decide : 2 ≠ 0),add_zero] at hw
    rw [hw,add_neg_cancel]
  let D := 1 + (2*z)^2
  have hd : D ≠ 0 := one_sq h _
  let t := -(2*z^2) / D
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two (pow_ne_zero 2 zw))) hd
  have d : 1 + 2*t = 1/D := by
    unfold t
    field_simp
    unfold D
    ring
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [d]; exact one_div_ne_zero hd
  · rw [show 2*t*(1+2*t) = -((2*z/D)^2) by rw [d]; unfold t; ring]
    exact neg_sq h (div_ne_zero (mul_ne_zero two zw) hd)
  · rw [show (1+t)^2 - (1+2*t)^2 = -((2*z*w/D)^2) by
          rw [d]
          unfold t
          field_simp
          unfold D
          linear_combination 4*z^2 * hw]
    exact neg_sq h (div_ne_zero (mul_ne_zero (mul_ne_zero two zw) ww) hd)

open Polynomial in
/-- The two unknown entries of the second traceless matrix are obtained
by solving a pair of quadratic polynomials over an odd finite field. -/
theorem coordinates (hp : p % 4 = 3) (t : ZMod p) (ht : 2*t ≠ 0) :
    ∃ x y : ZMod p, x^2 + (2*t*(1+y))*y = -(2*t) := by
  have hc : Fintype.card (ZMod p) % 2 = 1 := by rw [ZMod.card]; omega
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_X_pow (R := ZMod p) 2)
    (degree_quadratic (b := 2*t) (c := 2*t) ht) hc
  simp only [eval_pow,eval_X,eval_add,eval_mul,eval_C] at h
  exact ⟨x, y, by linear_combination h⟩

end Orth.AsymParameters
