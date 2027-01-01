import OrthCharts
import OrthProfile
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
For an orthogonal pair of associative operations let M record the
simultaneous left actions on X × X. Orthogonality separates the two
coordinates of M². Its rows are constant on pairs of principal left
ideals. This gives M³ = |X| M², hence |X| tr M = tr M².
-/

namespace Orth

open Function OrthCost Finset

variable {X : Type*} {f g : Op X}

theorem Pair.balanced (h : Pair f g) : Balanced f := by
  intro z
  let i := Equiv.ofBijective _ h
  exact Nat.card_congr
    (show {a : X × X // f a.1 a.2 = z} ≃ X from
      { toFun := fun a => g a.val.1 a.val.2
        invFun := fun b => ⟨i.symm (z,b),congrArg Prod.fst (i.apply_symm_apply (z,b))⟩
        left_inv := by
          rintro ⟨a,rfl⟩
          exact Subtype.ext (i.symm_apply_apply a)
        right_inv := fun b => congrArg Prod.snd (i.apply_symm_apply (z,b)) })

namespace Trace

def act (f g : Op X) (x : X) (u : X × X) : X × X := (f x u.1,g x u.2)

noncomputable def M (f g : Op X) : Matrix (X × X) (X × X) ℤ :=
  Matrix.of fun u v => ↑(Nat.card {x // act f g x u = v})

noncomputable def rightCount (f : Op X) (u v : X) : ℕ := Nat.card {x // f x u = v}

variable [Fintype X]

private theorem sum_test (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then (1 : ℤ) else 0) = ↑(Nat.card {x // P x}) := by
  classical
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem sum_pairs (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ u : X × X, if P u.1 ∧ Q u.2 then (1 : ℤ) else 0) =
      ↑(Nat.card {x // P x}) * ↑(Nat.card {y // Q y}) := by
  rw [Fintype.sum_prod_type,← sum_test P,← sum_test Q,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : P x <;> simp [h]

private theorem entry [DecidableEq X] (u v : X × X) :
    M f g u v = ∑ x, if act f g x u = v then 1 else 0 := by
  exact (sum_test (fun x => act f g x u = v)).symm

theorem mul_entry (B : Matrix (X × X) (X × X) ℤ) (u v : X × X) :
    (M f g * B) u v = ∑ x, B (act f g x u) v := by
  classical
  rw [Matrix.mul_apply]
  simp only [entry,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

/-- Orthogonality turns the two successive multipliers into independent
coordinates. -/
theorem square_entry (ha : Assoc f) (hb : Assoc g) (h : Pair f g)
    (u v : X × X) :
    (M f g * M f g) u v = ↑(rightCount f u.1 v.1) * ↑(rightCount g u.2 v.2) := by
  classical
  let i : X × X ≃ X × X := Equiv.ofBijective _ h
  let K (w : X × X) : ℤ := if f w.1 u.1 = v.1 ∧ g w.2 u.2 = v.2 then 1 else 0
  have ht (x y : X) :
      (if act f g y (act f g x u) = v then (1 : ℤ) else 0) = K (i (y,x)) := by
    change (if (f y (f x u.1),g y (g x u.2)) = v then (1 : ℤ) else 0) =
      (if f (f y x) u.1 = v.1 ∧ g (g y x) u.2 = v.2 then 1 else 0)
    rw [ha,hb]
    exact if_congr Prod.ext_iff rfl rfl
  rw [mul_entry]
  simp only [entry,ht]
  rw [sum_comm,← Fintype.sum_prod_type (fun w : X × X => K (i w)),Equiv.sum_comp]
  exact sum_pairs (fun x => f x u.1 = v.1) (fun y => g y u.2 = v.2)

private theorem count_mem (ha : Assoc f) (hb : Balanced f) (u v : X)
    (hv : v ∈ Row (rev f) u) :
    rightCount f u v = Nat.card (Fiber (rev f) u) := by
  obtain ⟨w,rfl⟩ := hv
  exact le_antisymm (fiber_move ha.rev_op hb.rev_op u w u)
    (fiber_move ha.rev_op hb.rev_op u u w)

omit [Fintype X] in
private theorem count_not_mem (u v : X) (hv : v ∉ Row (rev f) u) :
    rightCount f u v = 0 := by
  let _ : IsEmpty {x // f x u = v} := ⟨fun x => hv ⟨x.val,x.property⟩⟩
  simp [rightCount]

private theorem count_invariant (ha : Assoc f) (hb : Balanced f) (x u v : X) :
    rightCount f (f x u) v = rightCount f u v := by
  have he : Row (rev f) (f x u) = Row (rev f) u := row_eq ha.rev_op hb.rev_op ⟨x,rfl⟩
  by_cases hv : v ∈ Row (rev f) u
  · rw [count_mem ha hb _ v (he.symm ▸ hv),count_mem ha hb _ v hv]
    exact Profile.fiber_constant ha.rev_op hb.rev_op _ _
  rw [count_not_mem _ v (he.symm ▸ hv),count_not_mem _ v hv]

theorem cube (ha : Assoc f) (hb : Assoc g) (h : Pair f g) :
    M f g * (M f g * M f g) = (Nat.card X : ℤ) • (M f g * M f g) := by
  ext u v
  rw [mul_entry,Matrix.smul_apply]
  simp only [square_entry ha hb h,act,count_invariant ha h.balanced,
    count_invariant hb h.symm.balanced,sum_const,card_univ,Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul]

theorem trace_identity (ha : Assoc f) (hb : Assoc g) (h : Pair f g) :
    (Nat.card X : ℤ) * (M f g).trace = (M f g * M f g).trace := by
  classical
  let N := (Nat.card X : ℤ) • M f g - M f g * M f g
  have hN : N * M f g = 0 := by
    unfold N
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,cube ha hb h,sub_self]
  have hnil : IsNilpotent N := by
    use 2
    rw [pow_two]
    change N * ((Nat.card X : ℤ) • M f g - M f g * M f g) = 0
    rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,hN,smul_zero,zero_mul,sub_zero]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  unfold N at ht
  rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,sub_eq_zero] at ht
  exact ht

theorem trace_two (ha : Assoc f) (hb : Assoc g) (h : Pair f g) (e : X) :
    (M f g * M f g).trace = (Nat.card X : ℤ)^2 *
      ↑(Nat.card (Fiber (rev f) e)) * ↑(Nat.card (Fiber (rev g) e)) := by
  have diag (u : X × X) : (M f g * M f g) u u =
      (Nat.card (Fiber (rev f) e) : ℤ) * ↑(Nat.card (Fiber (rev g) e)) := by
    rw [square_entry ha hb h,count_mem ha h.balanced _ _ (self_mem ha.rev_op h.balanced.rev_op _),
      count_mem hb h.symm.balanced _ _ (self_mem hb.rev_op h.symm.balanced.rev_op _),
      Profile.fiber_constant ha.rev_op h.balanced.rev_op u.1 e,
      Profile.fiber_constant hb.rev_op h.symm.balanced.rev_op u.2 e]
  simp only [Matrix.trace,Matrix.diag_apply,diag,sum_const,card_univ,Fintype.card_prod,
    nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_mul,pow_two,mul_assoc]

private theorem fixed_iff (ha : Assoc f) (hb : Balanced f) (x y : X) :
    f x y = y ↔ f x x = x ∧ y ∈ Row f x := by
  constructor
  · intro hxy
    refine ⟨?_,y,hxy⟩
    exact cancel ha.rev_op hb.rev_op y x ⟨x,rfl⟩
      (self_mem ha.rev_op hb.rev_op x)
      (show f (f x x) y = f x y by rw [ha,hxy]; exact hxy)
  · rintro ⟨hx,t,rfl⟩
    rw [← ha,hx]

private theorem row_size (ha : Assoc f) (hb : Balanced f) (x e : X) :
    Nat.card (Row f x) = Nat.card (Row f e) := by
  have hpos : 0 < Nat.card (Fiber f x) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x,rfl⟩⟩,inferInstance⟩
  apply Nat.mul_left_cancel hpos
  rw [factor ha hb x,Profile.fiber_constant ha hb x e,factor ha hb e]

private theorem fixed_count [DecidableEq X] (ha : Assoc f) (hb : Balanced f) (x e : X) :
    Nat.card {y // f x y = y} = if f x x = x then Nat.card (Row f e) else 0 := by
  split
  next hx =>
    rw [← row_size ha hb x e]
    exact Nat.card_congr
      { toFun := fun y => ⟨y.val,((fixed_iff ha hb x y.val).mp y.property).2⟩
        invFun := fun y => ⟨y.val,(fixed_iff ha hb x y.val).mpr ⟨hx,y.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  next hx =>
    let _ : IsEmpty {y // f x y = y} :=
      ⟨fun y => hx ((fixed_iff ha hb x y.val).mp y.property).1⟩
    simp

theorem trace_one (ha : Assoc f) (hb : Assoc g) (h : Pair f g) (e : X) :
    (M f g).trace = (Nat.card {x // f x x = x ∧ g x x = x} : ℤ) *
      ↑(Nat.card (Row f e)) * ↑(Nat.card (Row g e)) := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,entry]
  rw [sum_comm,← sum_test (fun x => f x x = x ∧ g x x = x),sum_mul,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hr : (∑ u : X × X, if act f g x u = u then (1 : ℤ) else 0) =
      ↑(Nat.card {y // f x y = y}) * ↑(Nat.card {z // g x z = z}) := by
    rw [← sum_pairs (fun y => f x y = y) (fun z => g x z = z)]
    exact sum_congr rfl (fun u _ => if_congr Prod.ext_iff rfl rfl)
  rw [hr,fixed_count ha h.balanced x e,fixed_count hb h.symm.balanced x e]
  by_cases hx : f x x = x <;> by_cases hy : g x x = x <;> simp [hx,hy]

end Trace

/-- Exact common-idempotent count for any orthogonal pair. -/
theorem trace_count [Fintype X] (ha : Assoc f) (hb : Assoc g) (h : Pair f g) (e : X) :
    Nat.card {x // f x x = x ∧ g x x = x} * Nat.card (Row f e) * Nat.card (Row g e) =
      Nat.card X * Nat.card (Fiber (rev f) e) * Nat.card (Fiber (rev g) e) := by
  have ht := Trace.trace_identity ha hb h
  rw [Trace.trace_one ha hb h e,Trace.trace_two ha hb h e,pow_two,mul_assoc (Nat.card X : ℤ)
    (Nat.card X : ℤ),mul_assoc (Nat.card X : ℤ) ((Nat.card X : ℤ) * _)] at ht
  let _ : Nonempty X := ⟨e⟩
  apply Nat.mul_left_cancel (Nat.card_pos (α := X))
  exact_mod_cast ht

end Orth
