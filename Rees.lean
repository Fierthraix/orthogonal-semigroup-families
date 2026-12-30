import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.4.
A color determines one transversal. In each row every cell gets one color.
-/
namespace Rees
open Function

variable {A B G I J : Type*}

def Complete (m : A → A → A) : Prop :=
  ∃ f : A → A, Bijective f ∧ Bijective (fun x => m x (f x))

def Resolution (m : A → A → A) : Prop :=
  ∃ F : A → A → A, (∀ t, Bijective (F t)) ∧
    (∀ t, Bijective (fun x => m x (F t x))) ∧ (∀ x, Bijective (fun t => F t x))

theorem Resolution.complete [Nonempty A] {m : A → A → A} (h : Resolution m) :
    Complete m := by
  obtain ⟨F,hf,hp,_⟩ := h
  obtain ⟨t⟩ := ‹Nonempty A›
  exact ⟨F t,hf t,hp t⟩

theorem shifts (I : Type*) [Finite I] [Nonempty I] :
    ∃ f : I → I → I, (∀ i, Bijective (f i)) ∧ ∀ j, Bijective (fun i => f i j) := by
  let _ := Fintype.ofFinite I
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivFin I
  refine ⟨fun i j => e.symm (e i + e j),?_,?_⟩
  · intro i
    exact e.symm.bijective.comp ((Equiv.addLeft (e i)).bijective.comp e.bijective)
  · intro j
    exact e.symm.bijective.comp ((Equiv.addRight (e j)).bijective.comp e.bijective)

abbrev Carrier (G I J : Type*) := I × G × J

def mul [Group G] (P : J → I → G) (x y : Carrier G I J) : Carrier G I J :=
  (x.1,x.2.1 * P x.2.2 y.1 * y.2.1,y.2.2)

theorem associative [Group G] (P : J → I → G) (x y z : Carrier G I J) :
    mul P (mul P x y) z = mul P x (mul P y z) := by
  simp only [mul,mul_assoc]

noncomputable def cardEquiv (A B : Type*) [Finite A] [Finite B] (h : Nat.card A = Nat.card B) : A ≃ B :=
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

theorem viaEdges [Finite A] {T : Type*} [Finite T] (ht : Nat.card T = Nat.card A)
    (m : A → A → A) {E : T → Type*} (r c : ∀ t, E t → A)
    (hr : ∀ t, Bijective (r t)) (hc : ∀ t, Bijective (c t))
    (hp : ∀ t, Bijective (fun e => m (r t e) (c t e)))
    (cover : ∀ x y, ∃ t e, r t e = x ∧ c t e = y) : Resolution m := by
  let g : T ≃ A := cardEquiv T A ht
  let R t := Equiv.ofBijective (r t) (hr t)
  let F (t : T) (x : A) := c t ((R t).symm x)
  refine ⟨fun t => F (g.symm t),fun t => (hc _).comp (R _).symm.bijective,?_,?_⟩
  · intro t
    have d := (hp (g.symm t)).comp (R (g.symm t)).symm.bijective
    suffices (fun x => m x (F (g.symm t) x)) =
        ((fun e => m (r (g.symm t) e) (c (g.symm t) e)) ∘ (R (g.symm t)).symm) by
      rw [this]
      exact d
    funext x
    dsimp only [Function.comp_apply, F]
    rw [show r (g.symm t) ((R (g.symm t)).symm x) = x from (R _).apply_symm_apply _]
  · intro x
    apply Surjective.bijective_of_finite
    intro y
    obtain ⟨t,e,rfl,rfl⟩ := cover x y
    refine ⟨g t,?_⟩
    dsimp only
    rw [g.symm_apply_apply]
    change c t ((R t).symm (R t e)) = c t e
    rw [Equiv.symm_apply_apply]

theorem group [Finite G] [Group G] [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (P : J → I → G) (h : Complete (fun a b : G => a * b)) :
    Resolution (mul P) := by
  obtain ⟨F,hf,hp⟩ := h
  obtain ⟨L,hl,hl'⟩ := shifts I
  obtain ⟨R,hr,hr'⟩ := shifts J
  let U (t x : Carrier G I J) := (L t.1 x.1,
    (P x.2.2 (L t.1 x.1))⁻¹ * (F x.2.1 * t.2.1),R t.2.2 x.2.2)
  refine ⟨U,?_,?_,?_⟩
  · intro t
    apply Injective.bijective_of_finite
    rintro ⟨i,g,l⟩ ⟨j,k,m⟩ e
    simp only [U,Prod.mk.injEq] at e
    obtain rfl := (hl _).1 e.1
    obtain rfl := (hr _).1 e.2.2
    obtain rfl := hf.1 (mul_right_cancel (mul_left_cancel e.2.1))
    rfl
  · intro t
    apply Injective.bijective_of_finite
    rintro ⟨i,g,l⟩ ⟨j,k,m⟩ e
    simp only [U,mul,Prod.mk.injEq,mul_assoc,mul_inv_cancel_left] at e
    obtain rfl := e.1
    obtain rfl := (hr _).1 e.2.2
    have q := e.2.1
    rw [← mul_assoc,← mul_assoc] at q
    obtain rfl := hp.1 (mul_right_cancel q)
    rfl
  · intro x
    apply Injective.bijective_of_finite
    rintro ⟨i,g,l⟩ ⟨j,k,m⟩ e
    simp only [U,Prod.mk.injEq] at e
    obtain rfl := (hl' _).1 e.1
    obtain rfl := (hr' _).1 e.2.2
    obtain rfl := mul_left_cancel (mul_left_cancel e.2.1)
    rfl

end Rees
