import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Binomial averaging for the fixed-cardinality deletion bounds. -/
namespace Orth.Asy

open Finset

/-- The weight of all choices that leave d prescribed positions untouched. -/
private theorem untouched {n d : ℕ} (hd : d ≤ n) (x : ℝ) :
    (∑ m ∈ range (n+1), (1-x)^m * x^(n-m) * ((n-d).choose m : ℝ)) = x^d := by
  calc
    _ = ∑ m ∈ range (n-d+1), (1-x)^m * x^(n-m) * ((n-d).choose m : ℝ) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro m _ he
      rw [mem_range] at he
      rw [Nat.choose_eq_zero_of_lt (by omega : n-d < m), Nat.cast_zero, mul_zero]
    _ = ((1-x)+x)^(n-d) * x^d := by
      rw [add_pow, sum_mul]
      refine sum_congr rfl ?_
      intro m hm
      rw [mem_range] at hm
      rw [show n-m = n-d-m+d by omega, pow_add]
      ring
    _ = _ := by rw [sub_add_cancel, one_pow, one_mul]

/-- Average the bounds for each number m of deleted triples with binomial
weights. No divisibility or primality assumptions are needed. -/
theorem average {M b n k : ℕ} (hkn : k+1 ≤ n)
    (h : ∀ m : ℕ, m ≤ n → b * ((n-1).choose m - (n-(k+1)).choose m) ≤ n.choose m * M)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (b:ℝ)*x*(1-x^k) ≤ M := by
  let w (m : ℕ) := (1-x)^m * x^(n-m)
  have avg (d : ℕ) (hd : d ≤ n) :
      (∑ m ∈ range (n+1), w m * ((n-d).choose m : ℝ)) = x^d := untouched hd x
  have one : (∑ m ∈ range (n+1), w m * (n.choose m : ℝ)) = 1 := by
    simpa only [Nat.sub_zero, pow_zero] using avg 0 (Nat.zero_le n)
  have wt (m : ℕ) (hm : m ∈ range (n+1)) :
      (b:ℝ) * (w m * ((n-1).choose m : ℝ) - w m * ((n-(k+1)).choose m : ℝ))
        ≤ w m * (n.choose m : ℝ) * M := by
    have he : ((b * ((n-1).choose m - (n-(k+1)).choose m) : ℕ) : ℝ)
        ≤ ((n.choose m * M : ℕ) : ℝ) :=
      Nat.cast_le.mpr (h m (Nat.le_of_lt_succ (mem_range.mp hm)))
    rw [Nat.cast_mul, Nat.cast_sub (Nat.choose_le_choose m (by omega)), Nat.cast_mul] at he
    have hw : 0 ≤ w m := mul_nonneg (pow_nonneg (sub_nonneg.mpr hx') _) (pow_nonneg hx _)
    rw [← mul_sub, ← mul_assoc (b:ℝ), mul_comm (b:ℝ),
      mul_assoc (w m) (b:ℝ), mul_assoc (w m) (n.choose m : ℝ)]
    exact mul_le_mul_of_nonneg_left he hw
  have bound := sum_le_sum wt
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, avg 1 (by omega), avg _ hkn,
    one, one_mul, pow_one, pow_succ] at bound
  convert bound using 1
  ring


variable {M b n k : ℕ}

/-- The exact value obtained at x = exp(-log(k+1)/k). -/
theorem average_exp (hkn : k+1 ≤ n)
    (h : ∀ m : ℕ, m ≤ n → b * ((n-1).choose m - (n-(k+1)).choose m) ≤ n.choose m * M)
    (hk : 0 < k) :
    (b:ℝ) * Real.exp (-Real.log ((k:ℝ)+1) / k) * (k / ((k:ℝ)+1)) ≤ M := by
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hs : (0:ℝ) < (k:ℝ)+1 := by positivity
  let x := Real.exp (-Real.log ((k:ℝ)+1) / k)
  have hx : x ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.log_nonneg (by linarith))) pos.le)
  have power : x^k = ((k:ℝ)+1)⁻¹ := by
    unfold x
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ pos.ne', Real.exp_neg, Real.exp_log hs]
  have hv := average hkn h x (Real.exp_pos _).le hx
  rw [power, show 1 - ((k:ℝ)+1)⁻¹ = k / ((k:ℝ)+1) by field_simp; ring] at hv
  exact hv

theorem average_sharp (hkn : k+1 ≤ n)
    (h : ∀ m : ℕ, m ≤ n → b * ((n-1).choose m - (n-(k+1)).choose m) ≤ n.choose m * M)
    (hk : 0 < k) :
    (b:ℝ) * k / ((k:ℝ)+1) ^ ((1:ℝ) + 1/k) ≤ M := by
  have hs : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hv := average_exp hkn h hk
  rw [neg_div, Real.exp_neg] at hv
  rw [Real.rpow_add hs, Real.rpow_one, Real.rpow_def_of_pos hs, mul_one_div]
  convert hv using 1
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- A first-order lower bound using only the exponential tangent inequality. -/
theorem average_linear (hkn : k+1 ≤ n)
    (h : ∀ m : ℕ, m ≤ n → b * ((n-1).choose m - (n-(k+1)).choose m) ≤ n.choose m * M)
    (hk : 0 < k) :
    (b:ℝ) - b / ((k:ℝ)+1) * (Real.log ((k:ℝ)+1)+1) ≤ M := by
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hs : (0:ℝ) < (k:ℝ)+1 := by positivity
  calc
    _ = (b:ℝ) * (-Real.log ((k:ℝ)+1) / k + 1) * (k / ((k:ℝ)+1)) := by
      field_simp
      ring
    _ ≤ (b:ℝ) * Real.exp (-Real.log ((k:ℝ)+1) / k) * (k / ((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _))
        (div_nonneg pos.le hs.le)
    _ ≤ _ := average_exp hkn h hk


/-- The loss relative to 3p² for the three systems with 2k=p+1. -/
theorem average_loss {p : ℕ} (hp : 7 ≤ p) (he : 2*k = p+1)
    (h : ∀ m : ℕ, m ≤ p*(p-1) →
      (3*p*(p-1)) * ((p*(p-1)-1).choose m - (p*(p-1)-(k+1)).choose m) ≤
      (p*(p-1)).choose m * M) :
    3*(p:ℝ)^2 - 6*p*Real.log p - 9*p ≤ M := by
  have hkn : k+1 ≤ p*(p-1) :=
    (show k+1 ≤ p by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hv := average_linear hkn h (by omega)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one] at hv
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hk' : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hb : (p:ℝ)-1 ≤ 2 * ((k:ℝ)+1) := by
    have aux : (p:ℝ) ≤ 2 * ((k:ℝ)+1) := by exact_mod_cast (by omega : p ≤ 2*(k+1))
    linarith
  have hratio : 3*(p:ℝ)*(p-1) / ((k:ℝ)+1) ≤ 6 * (p:ℝ) := by
    apply (div_le_iff₀ hk').mpr
    calc
      _ ≤ 3 * (p:ℝ) * (2 * ((k:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hlog : Real.log ((k:ℝ)+1) ≤ Real.log p :=
    Real.log_le_log hk' (by exact_mod_cast (show k+1 ≤ p by omega))
  have hpos : 0 ≤ Real.log ((k:ℝ)+1) + 1 :=
    add_nonneg (Real.log_nonneg (by simp)) zero_le_one
  have loss := mul_le_mul hratio (add_le_add_left hlog 1) hpos
    (show 0 ≤ 6*(p:ℝ) by positivity)
  linarith only [loss, hv]

end Orth.Asy
