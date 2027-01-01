import MatBase
import AsymParameters

/-! The three matrix parameters for the asymmetric polarity construction. -/
namespace Orth.Asy

open Matrix

variable {F : Type} [Field F]

namespace TripleMatrix

/-- The elementary scalar and trace conditions used to build a cyclic triple. -/
structure Good (t : F) (A : Fin 3 → M F) : Prop where
  tr : ∀ i, (A i).trace = 2
  det : ∀ i, (A i).det = 1 + 2*t
  prod : ∀ i, (A i * A (i+1)).trace = 2 + 2*t
  sum : ∀ i, A i + A (i+1) + A (i+2) = (3:F) • (1 : M F)

private def lift (x y z : F) : M F := !![1+x, y; z, 1-x]

/-- Subtracting the identity from these blocks gives three traceless
matrices summing to zero. The single equation in `good_blocks` imposes
their equal norms and hence the equal pairwise inner products. -/
private def blocks (t x y : F) : Fin 3 → M F :=
  ![lift 0 (-(2*t)) 1, lift x (2*t*(1+y)) y, lift (-x) (-(2*t*y)) (-1-y)]

private theorem tr_lift (x y z : F) : (lift x y z).trace = 2 := by
  rw [lift, trace_fin_two_of]
  ring

private theorem det_lift (x y z : F) : (lift x y z).det = 1 - (x^2 + y*z) := by
  rw [lift, det_fin_two_of]
  ring

private theorem product_lift (x y z u v w : F) :
    (lift x y z * lift u v w).trace = 2 + 2*x*u + y*w + z*v := by
  simp [lift, trace_fin_two]
  ring

private theorem good_blocks (t x y : F) (h : x^2 + (2*t*(1+y))*y = -(2*t)) :
    Good t (blocks t x y) := by
  constructor
  · intro i
    fin_cases i <;> simp [blocks, tr_lift]
  · intro i
    fin_cases i <;> simp [blocks, det_lift]
    all_goals linear_combination -h
  · intro i
    fin_cases i <;> simp [blocks, product_lift]
    all_goals first | linear_combination -2 * h | ring
  · intro i
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [blocks, lift] <;> ring

private theorem twice (A B : M F) :
    (A * (A * B - 1)).trace =
      A.trace * (A * B).trace - A.det * B.trace - A.trace := by
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, Matrix.one_apply]
  ring

private theorem twice_right (A B : M F) :
    (B * (A * B - 1)).trace =
      B.trace * (A * B).trace - B.det * A.trace - B.trace := by
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, Matrix.one_apply]
  ring

private theorem det_sub_id (A : M F) :
    (A - 1).det = A.det - A.trace + 1 := by
  simp [det_fin_two, trace_fin_two]
  ring

private theorem square_trace (A : M F) :
    (A * A).trace = A.trace^2 - 2 * A.det := by
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

/-- Multiplication by A followed by the trace forces the scalar coefficient
to be 1. An ordinary trace then forces the other coefficient to be 1.
The resulting B = C contradicts the trace of BC when 6t is nonzero. -/
theorem independent {t : F} {A B C : M F}
    (ht : t ≠ 0) (hd : 1 + 2*t ≠ 0) (h₂ : (2:F) ≠ 0) (h₆ : (6:F) ≠ 0)
    (ta : A.trace = 2) (tb : B.trace = 2) (tc : C.trace = 2)
    (da : A.det = 1 + 2*t) (db : B.det = 1 + 2*t)
    (ab : (A*B).trace = 2 + 2*t) (ac : (A*C).trace = 2 + 2*t)
    (bc : (B*C).trace = 2 + 2*t) (a b : F) :
    A * C ≠ a • (1 : M F) + b • (A * B - 1) := by
  intro he
  have ha : a = 1 := by
    have h := twice A C
    rw [ac, he, add_sub_assoc, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_sub, trace_smul,
      twice, ta, tb, tc, da, ab, smul_eq_mul, smul_eq_mul] at h
    apply mul_left_cancel₀ h₂
    linear_combination h
  have hb : b = 1 := by
    have h := congrArg Matrix.trace he
    rw [trace_add, trace_smul, trace_smul, trace_sub, trace_one, Fintype.card_fin,
      Nat.cast_ofNat, ab, ac, smul_eq_mul, smul_eq_mul, ha] at h
    apply mul_left_cancel₀ (mul_ne_zero h₂ ht)
    linear_combination -h
  rw [ha, hb, one_smul, one_smul, add_sub_cancel] at he
  have hh := congrArg (fun m => A.adjugate * m) he
  simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, da] at hh
  have heq : C = B := by
    have hz : (1+2*t) • (C-B) = 0 := by rw [smul_sub, hh, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hd)
  rw [heq, square_trace, tb, db] at bc
  apply mul_ne_zero h₆ ht
  linear_combination -bc

private theorem sandwich (A B : M F) :
    (A * B - 1) * A = ((A*B).trace - 1) • A -
      A.det • (B.trace • (1 : M F) - B) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;> ring

private theorem prod_id {t : F} {A B C : M F}
    (tb : B.trace = 2) (da : A.det = 1 + 2*t) (ab : (A*B).trace = 2 + 2*t)
    (sum : A + B + C = (3:F) • (1 : M F)) :
    (A * B - 1) * A = (1 + 2*t) • (1 - C) := by
  rw [sandwich, ab, da, tb, show 2 + 2*t - 1 = 1 + 2*t by ring, ← smul_sub]
  have eq : A - ((2:F) • (1 : M F) - B) = 1 - C := by
    rw [sub_sub_eq_add_sub, sub_eq_sub_iff_add_eq_add]
    rw [sum]
    ext j k
    fin_cases j <;> fin_cases k <;> simp <;> ring
  rw [eq]

private theorem shift_prod (A B : M F) :
    B * (A * B - 1) = (B * A - 1) * B := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

private theorem double (i : Fin 3) : i + 1 + 1 = i + 2 := by decide +revert
private theorem round (i : Fin 3) : i + 2 + 1 = i := by decide +revert

variable {t : F} {A : Fin 3 → M F}

theorem Good.prod_back (g : Good t A) (i : Fin 3) :
    (A i * A (i+2)).trace = 2 + 2*t := by
  rw [trace_mul_comm]
  simpa only [round] using g.prod (i+2)

theorem Good.ka (g : Good t A) (i : Fin 3) :
    (A i * A (i+1) - 1) * A i = (1 + 2*t) • (1 - A (i+2)) :=
  prod_id (g.tr _) (g.det _) (g.prod i) (g.sum i)

theorem Good.bk (g : Good t A) (i : Fin 3) :
    A (i+1) * (A i * A (i+1) - 1) = (1 + 2*t) • (1 - A (i+2)) := by
  rw [shift_prod]
  apply prod_id (g.tr _) (g.det _)
  · rw [trace_mul_comm, g.prod]
  · rw [add_comm (A (i+1)) (A i)]
    exact g.sum i

theorem Good.intertwine (g : Good t A) (i : Fin 3) :
    (A i * A (i+1) - 1) * (A i * A (i+2)) =
      (A (i+2) * A (i+1)) * (A i * A (i+1) - 1) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (A (i+2)), g.ka, g.bk,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]

/-- The scalar products in the trace argument excluding a label's own blocker. -/
theorem Good.trace_obstruction (g : Good t A) (i : Fin 3) :
    ((A i - 1).adjugate * (A i * A (i+1))).trace = 2*t := by
  have aux (X : M F) : (X - 1).adjugate = X.adjugate - 1 := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [adjugate_fin_two]
  rw [aux, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, g.prod, g.tr, g.det, smul_eq_mul]
  ring

theorem Good.step {D : Data F} (g : Good t D.A) (i : Fin 3) :
    D.K i * (D.A i * D.A (i+2)) = (D.A (i+2) * D.A (i+1)) * D.K i := by
  rw [D.rel]
  exact g.intertwine i

private theorem chain {P Q X Y Z : M F} (a : P*X = Y*P) (b : Q*Y = Z*Q) :
    Q * P * X = Z * (Q * P) := by
  rw [Matrix.mul_assoc, a, ← Matrix.mul_assoc, b, Matrix.mul_assoc]

/-- The product of the three transports commutes with the original heavy pencil. -/
theorem Good.cycle {D : Data F} (g : Good t D.A) (i : Fin 3) :
    Commute (D.K (i+1) * (D.K (i+2) * D.K i)) (D.A i * D.A (i+2)) := by
  have h : ∀ j : Fin 3, j+2+2 = j+1 := by decide
  let W (j : Fin 3) := D.A j * D.A (j+2)
  have step (j : Fin 3) : D.K j * W j = W (j+2) * D.K j := by
    unfold W
    rw [h]
    exact g.step j
  have hc := chain (chain (step i) (step (i+2))) (step (i+2+2))
  simp only [h, show ∀ j : Fin 3, j+1+2 = j by decide] at hc
  exact hc

theorem Good.detK (g : Good t A) (i : Fin 3) :
    (A i * A (i+1) - 1).det = 2*t*(1+2*t) := by
  rw [det_sub_id, det_mul, g.det, g.det, g.prod]
  ring

theorem Good.trK (g : Good t A) (i : Fin 3) :
    (A i * A (i+1) - 1).trace = 2*t := by
  rw [trace_sub, g.prod, trace_one, Fintype.card_fin, Nat.cast_ofNat]
  ring

private theorem not_four_sq (h₂ : (2:F) ≠ 0) {x : F} (h : ¬ IsSquare x) :
    ¬ IsSquare (4*x) := by
  rintro ⟨b, hb⟩
  apply h
  refine ⟨b/2, ?_⟩
  rw [div_mul_div_comm, ← hb]
  field_simp
  ring

def Good.toData (g : Good t A) (ht : t ≠ 0) (hd : 1 + 2*t ≠ 0)
    (h₂ : (2:F) ≠ 0) (h₆ : (6:F) ≠ 0)
    (hs : ¬ IsSquare (2*t*(1+2*t))) (hc : ¬ IsSquare ((1+t)^2 - (1+2*t)^2)) :
    Data F where
  A := A
  K i := A i * A (i+1) - 1
  tr := g.tr
  inv i := by rw [g.det]; exact hd
  rel _ := rfl
  sign i := by rw [g.detK]; exact hs
  disc i := by
    rw [g.trK, g.detK, show (2*t)^2 - 4*(2*t*(1+2*t)) =
      4*((1+t)^2 - (1+2*t)^2) by ring]
    exact not_four_sq h₂ hc
  zeroL i := by rw [twice, g.tr, g.tr, g.det, g.prod]; ring
  zeroR i := by rw [twice_right, g.tr, g.tr, g.det, g.prod]; ring
  independent i := independent ht hd h₂ h₆ (g.tr _) (g.tr _) (g.tr _) (g.det _) (g.det _)
    (g.prod i) (g.prod_back i) (by simpa only [double] using g.prod (i+1))

open Orth.AsymParameters

theorem exists_good {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (hmod : p % 4 = 3) :
    ∃ (t : ZMod p) (D : Data (ZMod p)), Good t D.A := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₆ : (6 : ZMod p) ≠ 0 := by
    change ((6 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨t, ht, hd, hs, hc⟩ := exists_parameter hmod
  obtain ⟨x,y,h⟩ := coordinates hmod t (mul_ne_zero h₂ ht)
  have g := good_blocks t x y h
  exact ⟨t,g.toData ht hd h₂ h₆ hs hc,g⟩

end TripleMatrix

/-- The matrix data for the three systems exist over every prime field
of order at least seven congruent to three modulo four. -/
theorem exists_data {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (hmod : p % 4 = 3) :
    Nonempty (Data (ZMod p)) := by
  obtain ⟨_,D,_⟩ := TripleMatrix.exists_good hp hmod
  exact ⟨D⟩

end Orth.Asy
