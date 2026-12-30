import OrthRect
import Rees
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.FinCases

/-!
Every Rees matrix operation with finite nonempty index sets occurs in
an orthogonal triple. For group indices the formulas work at any cardinality.
We also characterize the row-kernel rigidity of this particular triple.
-/

namespace Orth.Triple

open Function

variable {U V H : Type*}

abbrev Space (U V H : Type*) := U × V × H

def rees [Group H] (P : V → U → H) : Op (Space U V H) :=
  fun x y => (x.1,y.2.1,x.2.2 * P x.2.1 y.1 * y.2.2)

def second [Group U] : Op (Space U V H) :=
  fun x y => (x.1*y.1,x.2.1,y.2.2)

def third [Group V] : Op (Space U V H) :=
  fun x y => (y.1,x.2.1*y.2.1,x.2.2)

private theorem recover {X : Type*} {f g : Op X} (undo : X → X → X × X)
    (hl : ∀ x y, undo (f x y) (g x y) = (x,y))
    (hr : ∀ a b, f (undo a b).1 (undo a b).2 = a ∧ g (undo a b).1 (undo a b).2 = b) :
    Pair f g := by
  constructor
  · rintro ⟨x,y⟩ ⟨z,t⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact (hl x y).symm.trans ((congrArg₂ undo h1 h2).trans (hl z t))
  · rintro ⟨a,b⟩
    exact ⟨undo a b,Prod.ext (hr a b).1 (hr a b).2⟩

section Groups

variable [Group U] [Group V] [Group H] (P : V → U → H)

omit [Group V] in
theorem first_second : Pair (rees P) second := by
  refine recover (fun a b =>
    ((a.1,b.2.1,a.2.2 * b.2.2⁻¹ * (P b.2.1 (a.1⁻¹ * b.1))⁻¹),
      (a.1⁻¹*b.1,a.2.1,b.2.2))) ?_ ?_
  · intro x y
    simp [rees,second]
  · intro a b
    simp [rees,second]

omit [Group U] in
theorem first_third : Pair (rees P) third := by
  refine recover (fun a b =>
    ((a.1,b.2.1*a.2.1⁻¹,b.2.2),
      (b.1,a.2.1,(b.2.2 * P (b.2.1*a.2.1⁻¹) b.1)⁻¹ * a.2.2))) ?_ ?_
  · intro x y
    simp [rees,third,mul_assoc]
  · intro a b
    simp [rees,third,mul_assoc]

omit [Group H] in
theorem second_third : Pair (second : Op (Space U V H)) third := by
  refine recover (fun a b =>
    ((a.1*b.1⁻¹,a.2.1,b.2.2),(b.1,a.2.1⁻¹*b.2.1,a.2.2))) ?_ ?_
  · intro x y
    simp [second,third]
  · intro a b
    simp [second,third]

def ops : Fin 3 → Op (Space U V H)
  | 0 => rees P
  | 1 => second
  | 2 => third

@[simp] theorem ops_zero : ops P 0 = rees P := rfl
@[simp] theorem ops_one : ops P 1 = second := rfl
@[simp] theorem ops_two : ops P 2 = third := rfl

theorem family : Family (ops P) := by
  constructor
  · intro i x y z
    fin_cases i <;> simp [ops,rees,second,third,mul_assoc]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact first_second P
    · exact first_third P
    · exact (first_second P).symm
    · exact (hij rfl).elim
    · exact second_third
    · exact (first_third P).symm
    · exact second_third.symm
    · exact (hij rfl).elim

/-- Rigidity of this triple is equivalent to factorization of the
sandwich entries into a function of the row and a function of the column. -/
theorem rigid_iff : Rigid (ops P) ↔
    ∀ v u, P v u = P v 1 * (P 1 1)⁻¹ * P 1 u := by
  constructor
  · intro h v u
    have ht := h 0 (1,v,1) (1,1,P v 1 * (P 1 1)⁻¹) (1,1,1) (u,1,1)
      (by simp [rees])
    simpa only [ops_zero,rees,mul_one,one_mul] using
      congrArg (fun z : Space U V H => z.2.2) ht
  · intro hp i x y s t h
    fin_cases i
    · change rees P x s = rees P y s at h
      change rees P x t = rees P y t
      have he := mul_right_cancel (Prod.mk.inj (Prod.mk.inj h).2).2
      change x.2.2 * P x.2.1 s.1 = y.2.2 * P y.2.1 s.1 at he
      rw [hp x.2.1 s.1,hp y.2.1 s.1,← mul_assoc,← mul_assoc y.2.2] at he
      refine Prod.ext (Prod.mk.inj h).1 (Prod.ext rfl ?_)
      change x.2.2 * P x.2.1 t.1 * t.2.2 = y.2.2 * P y.2.1 t.1 * t.2.2
      rw [hp x.2.1 t.1,hp y.2.1 t.1,← mul_assoc x.2.2,← mul_assoc y.2.2,
        mul_right_cancel he]
    · change second x s = second y s at h
      change second x t = second y t
      simp only [second,Prod.mk.injEq,mul_left_inj] at h ⊢
      exact h
    · change third x s = third y s at h
      change third x t = third y t
      simp only [third,Prod.mk.injEq,mul_left_inj] at h ⊢
      exact h

end Groups

private noncomputable abbrev cyclic (T : Type*) [Finite T] [Nonempty T] : Group T :=
  let _ := Fintype.ofFinite T
  let _ : NeZero (Fintype.card T) := ⟨Fintype.card_pos.ne'⟩
  let d : T ≃ Multiplicative (ZMod (Fintype.card T)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_multiplicative,ZMod.card])
  d.group

/-- Transfer the construction to the usual Rees coordinate order
using cyclic group structures on the finite index sets. -/
theorem contains_rees [Finite U] [Finite V] [Group H] (P : V → U → H) :
    ∃ a : Fin 3 → Op (Rees.Carrier H U V), Family a ∧ a 0 = Rees.mul P := by
  by_cases hx : Nonempty (Rees.Carrier H U V)
  · let _ : Nonempty U := hx.map Prod.fst
    let _ : Nonempty V := hx.map (fun x => x.2.2)
    let _ : Group U := cyclic U
    let _ : Group V := cyclic V
    let d : Rees.Carrier H U V ≃ Space U V H :=
      Equiv.prodCongr (Equiv.refl U) (Equiv.prodComm H V)
    let a (i : Fin 3) (x y : Rees.Carrier H U V) := d.symm (ops P i (d x) (d y))
    refine ⟨a,⟨?_,?_⟩,rfl⟩
    · intro i x y z
      simp only [a,Equiv.apply_symm_apply,(family P).1]
    · intro i j hij
      exact (Equiv.prodCongr d.symm d.symm).bijective.comp
        (((family P).2 i j hij).comp (Equiv.prodCongr d d).bijective)
  · refine ⟨fun _ => Rees.mul P,⟨fun _ => Rees.associative P,?_⟩,rfl⟩
    intro i j _
    exact ⟨fun x => (hx ⟨x.1⟩).elim,fun x => (hx ⟨x.1⟩).elim⟩

namespace Thirty

abbrev U₂ := Multiplicative (ZMod 2)
abbrev V₃ := Multiplicative (ZMod 3)
abbrev H₅ := Multiplicative (ZMod 5)
abbrev X := Space U₂ V₃ H₅

/-- Modular addition in each cyclic coordinate is written multiplicatively.
The sandwich contributes 0 on the identity row and column, 1 elsewhere. -/
def P (v : V₃) (u : U₂) : H₅ :=
  if v = 1 ∨ u = 1 then 1 else Multiplicative.ofAdd 1

def x : X := (1,Multiplicative.ofAdd 1,1)
def y : X := (Multiplicative.ofAdd 1,1,1)
def e : X := (1,1,1)

theorem order : Fintype.card X = 30 := by
  simp only [X,Space,U₂,V₃,H₅,Fintype.card_prod,Fintype.card_multiplicative,ZMod.card]

theorem counterexample :
    ops P 0 e e = e ∧ ops P 0 (ops P 0 x e) y ≠ ops P 0 x y := by decide

theorem not_middle : ¬ middle (ops P 0) e :=
  fun h => counterexample.2 (h x y)

theorem not_rigid : ¬ Rigid (ops P) :=
  fun h => counterexample.2 (Rigid.middle (family P) h 0 e counterexample.1 x y)

theorem witness :
    Fintype.card X = 30 ∧ Family (ops P) ∧ ¬ Rigid (ops P) ∧
      ∃ z, ops P 0 z z = z ∧ ¬ middle (ops P 0) z :=
  ⟨order,family P,not_rigid,e,counterexample.1,not_middle⟩

end Thirty

end Orth.Triple
