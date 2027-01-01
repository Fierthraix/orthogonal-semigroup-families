import OrthExtremal
import Mathlib.Tactic.Group

namespace Orth
open Function OrthCost

universe u
variable {X : Type u} [Fintype X] {m : Op X}

def Rectangular (m : Op X) : Prop :=
  ∃ (I J G : Type u) (_ : Finite I) (_ : Finite J) (_ : Finite G)
    (_ : Group G) (d : X ≃ I × G × J), ∀ x y, d (m x y) =
      ((d x).1,(d x).2.1 * (d y).2.1,(d y).2.2)

abbrev Corner (m : Op X) (e : X) := {x : X // m e x = x ∧ m x e = x}

theorem corner_group (ha : Assoc m) (hb : Balanced m)
    (e : X) (he : m e e = e) :
    ∃ _ : Group (Corner m e), (1 : Corner m e).val = e ∧
      ∀ a b : Corner m e, (a * b).val = m a.val b.val := by
  let op (x y : Corner m e) : Corner m e := ⟨m x.val y.val,
    by rw [← ha,x.property.1], by rw [ha,y.property.2]⟩
  let o : Corner m e := ⟨e,he,he⟩
  have eq (a b c : Corner m e) : op (op a b) c = op a (op b c) :=
    Subtype.ext (ha a.val b.val c.val)
  have left (a : Corner m e) : op o a = a := Subtype.ext a.property.1
  have inj (a : Corner m e) : Injective (fun z => op z a) := by
    intro b c h
    exact Subtype.ext (cancel ha.rev_op hb.rev_op a.val e
      ⟨b.val,b.property.2⟩ ⟨c.val,c.property.2⟩ (congrArg Subtype.val h))
  choose inv hi using fun a => (inj a).bijective_of_finite.2 o
  let _ : Mul (Corner m e) := ⟨op⟩
  let _ : One (Corner m e) := ⟨o⟩
  let _ : Inv (Corner m e) := ⟨inv⟩
  exact ⟨Group.ofLeftAxioms eq left hi,rfl,fun _ _ => rfl⟩

def middle (m : Op X) (e : X) : Prop := ∀ x y, m (m x e) y = m x y

theorem first_coord (a : Assoc m) (hb : Balanced m) (e : X) :
    ∃ i : X → Fiber m e, (∀ x, (i x).val ∈ Row m x) ∧ ∀ x y, i (m x y) = i x := by
  have ex (x : X) : ∃ k : X, m e (m x k) = m e e := by
    have h : m e e ∈ Row m (m e x) := by
      rw [row_eq a hb (x := e) ⟨x,rfl⟩]
      exact ⟨e,rfl⟩
    obtain ⟨k,hk⟩ := h
    exact ⟨k,(a e x k).symm.trans hk⟩
  choose k hk using ex
  refine ⟨fun x => ⟨m x (k x),hk x⟩,fun x => ⟨k x,rfl⟩,?_⟩
  intro x y
  exact Subtype.ext (cancel a hb e x ⟨m y (k (m x y)),(a _ _ _).symm⟩
    ⟨k x,rfl⟩ ((hk _).trans (hk _).symm))

omit [Fintype X] in
theorem split_corner (a : Assoc m) {e : X} (h : middle m e) (he : m e e = e) :
    ∃ g : X → Corner m e, (∀ x, (g x).val = m (m e x) e) ∧
      ∀ x y, (g (m x y)).val = m (g x).val (g y).val := by
  let g (x : X) : Corner m e := ⟨m (m e x) e,by rw [← a,← a,he],by rw [a _ e e,he]⟩
  refine ⟨g,fun _ => rfl,?_⟩
  intro x y
  dsimp only [g]
  rw [h,← a _ _ e,← a (m e x) e y,h,← a]

omit [Fintype X] in
theorem corner_eq (a : Assoc m) {e : X} (he : m e e = e) :
    Nat.card (Corner m e) = Nat.card (Intersection m e) := by
  have hh (x : X) : (m e x = x ∧ m x e = x) ↔ x ∈ Intersection m e := by
    constructor
    · exact fun h => ⟨⟨x,h.1⟩,⟨x,h.2⟩⟩
    intro h
    constructor
    · obtain ⟨t,rfl⟩ := h.1
      rw [← a,he]
    · obtain ⟨t,h'⟩ := h.2
      change m t e = x at h'
      rw [← h',a,he]
  exact Nat.card_congr (Equiv.subtypeEquivRight hh)

theorem principal_eq (a : Assoc m) (b : Balanced m) {u x y : X}
    (hx : u ∈ Row m x) (hy : u ∈ Row m y) : x ∈ Row m y := by
  rw [← row_eq a b hy,row_eq a b hx]
  exact self_mem a b _

theorem coordinates (a : Assoc m) (b : Balanced m) (e : X)
    (he : m e e = e) (hm : middle m e) :
    ∃ _ : Group (Corner m e), ∃ d : X ≃ Fiber m e × Corner m e × Fiber (rev m) e,
      ∀ x y, d (m x y) = ((d x).1,(d x).2.1 * (d y).2.1,(d y).2.2) := by
  obtain ⟨grp,_,hgrp⟩ := corner_group a b e he
  obtain ⟨i,hi,hi'⟩ := first_coord a b e
  obtain ⟨j,hj,hj'⟩ := first_coord a.rev_op b.rev_op e
  obtain ⟨g,hg,hg'⟩ := split_corner a hm he
  let d (x : X) := (i x,g x,j x)
  have hd : Bijective d := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro x y eq
      change (i x,g x,j x) = (i y,g y,j y) at eq
      simp only [Prod.mk.injEq] at eq
      have rx := principal_eq a b (hi x) (show (i x).val ∈ Row m y by rw [eq.1]; exact hi y)
      have lx := principal_eq a.rev_op b.rev_op (hj x)
        (show (j x).val ∈ Row (rev m) y by rw [eq.2.2]; exact hj y)
      have hx : m e x ∈ Row (rev m) y := by
        rw [← row_eq a.rev_op b.rev_op lx]
        exact ⟨e,rfl⟩
      have ec : m (m e x) e = m (m e y) e := by rw [← hg,← hg,eq.2.1]
      have hl := cancel a.rev_op b.rev_op e y hx (show m e y ∈ Row (rev m) y from ⟨e,rfl⟩) ec
      exact cancel a b e y rx (self_mem a b y) hl
    · rw [Nat.card_prod,Nat.card_prod,corner_eq a he,mul_comm (Nat.card (Intersection m e)),
        ← mul_assoc,triple_factor a b e]
  refine ⟨grp,Equiv.ofBijective d hd,?_⟩
  intro x y
  exact Prod.ext (hi' x y) (Prod.ext (Subtype.ext ((hg' x y).trans (hgrp _ _).symm)) (hj' y x))

theorem has_identity_cell (a : Assoc m) (b : Balanced m) [Nonempty X]
    (hr : ∀ x y s t, m x s = m y s → m x t = m y t) : ∃ e, m e e = e ∧ middle m e := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,hy⟩ := self_mem a.rev_op b.rev_op x
  change m y x = x at hy
  have ht (z) := hr (m y y) y x z (by rw [a,hy,hy])
  let e := m y y
  have he : m e e = e := by
    rw [ht,show m y e = e by change m y (m y y) = _; rw [← a,ht]]
  exact ⟨e,he,fun u v => hr (m u e) u e v (by rw [a,he])⟩

variable {A : Type*} [Fintype A] {f : A → Op X}

theorem rectangular [Nonempty X] (h : Family f) (hn : 1 < Fintype.card A)
    (hr : Rigid f) (i : A) : Rectangular (f i) := by
  have hb : Balanced (f i) := balanced h hn i
  obtain ⟨e,he,hm⟩ := has_identity_cell (h.1 i) hb (hr i)
  obtain ⟨grp,d,hd⟩ := coordinates (h.1 i) hb e he hm
  exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,grp,d,hd⟩

theorem cube_rectangular {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^3)
    (h : Family f) (hm : Fintype.card A = p^2+p+1) (i : A) : Rectangular (f i) := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; exact pow_pos hp.pos _)
  exact rectangular h (by have := hp.pos; omega) (cube_extremal hp hn h hm).2 i

theorem square_rectangular {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hn : Fintype.card X = p^2)
    (h : Family f) (hm : Fintype.card A = 3*(p+1)/2) (i : A) : Rectangular (f i) := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; exact pow_pos hp.pos _)
  exact rectangular h (by have := hp.two_le; omega) (square_extremal hp ho hn h hm).2 i

end Orth
