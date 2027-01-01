import Count
/-! Two rotations in the absence of a square root of minus one. -/
namespace Orth.Radii
open Polar QuadraticAlgebra
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {d : F} [hd : Fact (¬ IsSquare d)]

/-- Multiplying the selected input by t switches the sign of its norm.
The two admissible choices require only two holes per reciprocal radius. -/
theorem choose_sign {t : E d} (ht : ¬IsSquare (norm t)) {u : E d} (hu : norm u ≠ 1) :
    ∃ x y : E d, x ≠ 0 ∧ y ≠ 0 ∧ Open (t / star t) u x ∧ Open (t / star t) u y ∧
      IsSquare ((1 - norm u) * norm x) ∧ ¬IsSquare ((1 - norm u) * norm y) := by
  classical
  obtain ⟨x,hx,he⟩ := directions u
  have htn : t ≠ 0 := fun hz => ht (by rw [hz,norm_zero]; exact IsSquare.zero)
  have h₁ : Open (t / star t) u x := fun h => Or.inl (he h)
  have h₂ : Open (t / star t) u (t*x) := by
    intro h
    right
    have h' : star (t / star t) * t = star t := by
      calc
        _ = star (star t * (t / star t)) := by rw [star_mul,star_star]
        _ = star t := by rw [mul_comm,div_mul_cancel₀ _ (star_ne_zero.mpr htn)]
    rw [star_mul,he h,star_mul]
    conv_lhs => rhs; rw [← h']
    ring
  have hx' : (1 - norm u) * norm x ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (Ne.symm hu)) (nz hx)
  have ht' : (1 - norm u) * norm (t*x) ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (Ne.symm hu)) (nz (mul_ne_zero htn hx))
  have hc : quadraticChar F ((1 - norm u) * norm (t*x)) =
      -quadraticChar F ((1 - norm u) * norm x) := by
    rw [map_mul norm,show (1-norm u) * (norm t * norm x) = norm t * ((1-norm u)*norm x) by ring,
      map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr ht,neg_one_mul]
  by_cases h : IsSquare ((1 - norm u) * norm x)
  · refine ⟨x,t*x,hx,mul_ne_zero htn hx,h₁,h₂,h,quadraticChar_neg_one_iff_not_isSquare.mp ?_⟩
    rw [hc,(quadraticChar_one_iff_isSquare hx').mpr h]
  · refine ⟨t*x,x,mul_ne_zero htn hx,hx,h₂,h₁,(quadraticChar_one_iff_isSquare ht').mp ?_,h⟩
    rw [hc,quadraticChar_neg_one_iff_not_isSquare.mpr h,neg_neg]


theorem two (hd' : d = -1) {t : E d} (ht : ¬IsSquare (norm t)) :
    ∃ f : Label (t / star t) true ⊕ Label (t / star t) true ⊕ Empty → Op (V d),
      Family f := by
  let a := t / star t
  let I := Label a true
  choose x y hx hy ox oy sx sy using fun i : I => choose_sign ht i.property.1.1
  have nz₁ (i : I) {z : E d} (hz : z ≠ 0) (b : Bool) :
      (form d).dot (graph b i.val z) (graph b i.val z) ≠ 0 := by
    rw [self_dot]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm i.property.1.1)) (nz hz)
  let l (i : I) : PlaneFrame a false i.val :=
    ⟨⟨graph false i.val (w d*x i),graph false i.val (x i),
       ((form d).sym _ _).trans (cross_dot _ _ _),
       nz₁ i (mul_ne_zero w_ne (hx i)) false,nz₁ i (hx i) false⟩,x i,hx i,Or.inr ⟨rfl,rfl⟩⟩
  let m (i : I) : PlaneFrame a true i.val :=
    ⟨⟨graph true i.val (y i),graph true i.val (w d*y i),cross_dot _ _ _,
       nz₁ i (hy i) true,nz₁ i (mul_ne_zero w_ne (hy i)) true⟩,y i,hy i,Or.inl ⟨rfl,rfl⟩⟩
  refine Frame.family _ _ (fun k : Empty => k.elim) (pack (fun _ => false) l)
    (pack (fun _ => true) m) (fun k => k.elim) ?_ (fun _ k => k.elim) (fun k => k.elim)
  intro i j
  refine ⟨?_,?_,outside (l i) i.property.1 (u := j.val) (b := true)
    ⟨_,hy j,oy j,rfl⟩ (fun _ => by decide),outside (m j) j.property.1
    (u := i.val) (b := false) ⟨_,hx i,ox i,rfl⟩ (fun _ => by decide)⟩
  · dsimp only [l]
    rw [self_dot,map_mul,w_norm,show -d = 1 by rw [hd',neg_neg],one_mul]
    exact sx i
  · dsimp only [m]
    rw [self_dot,map_mul,w_norm,show -d = 1 by rw [hd',neg_neg],one_mul]
    exact sy j

end
end Orth.Radii

