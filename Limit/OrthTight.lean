import OrthUpper

/-!
The equality case in the three counts of collisions. Includes a general
rigidity argument which does not use Rees structure theory.
-/

namespace Orth
open Function Finset

variable {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

noncomputable def cost (g : Op X) (e : X) :=
  Nat.card {x // g x e = g e e} + Nat.card {x // g e x = g e e} +
    Nat.card {x // g x e = g e x}

theorem covered (h : Family f) (e : X) (l r : X → X × X) (hl : ∀ x, l x = r x → x = e)
    (sat : (∑ i, Nat.card {x // f i (l x).1 (l x).2 = f i (r x).1 (r x).2}) + 1 =
      Fintype.card X + Fintype.card A) :
    ∀ x, x ≠ e → ∃ i, f i (l x).1 (l x).2 = f i (r x).1 (r x).2 := by
  classical
  let C (i : A) (x : X) := f i (l x).1 (l x).2 = f i (r x).1 (r x).2
  have ub (x : X) : #(univ.filter (fun i => C i x)) + (if e = x then 1 else 0) ≤
      1 + (if e = x then Fintype.card A else 0) := by
    by_cases hx : e = x
    · simp only [hx,ite_true,add_comm 1]
      exact Nat.add_le_add_right (card_filter_le _ _) _
    simp only [hx,ite_false,add_zero]
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    exact hx (hl x ((h.2 i j hn).1 (Prod.ext (mem_filter.mp hi).2 (mem_filter.mp hj).2))).symm
  intro v hv
  by_contra hn
  have hz : univ.filter (fun i => C i v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun i hi => hn ⟨i,(mem_filter.mp hi).2⟩
  have tot := sum_lt_sum (s := univ) (fun x _ => ub x)
    ⟨v,mem_univ _,by simp [hz,Ne.symm hv]⟩
  rw [sum_add_distrib,sum_add_distrib] at tot
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,smul_eq_mul,mul_one,card_filter] at tot
  rw [sum_comm] at tot
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] at sat
  exact (ne_of_lt tot) sat

/-- Every kind of collision must be exhausted, and each operation
has to attain the minimum of the local cost. -/
def Tight (f : A → Op X) (q : ℕ) : Prop :=
  (∀ i e, cost (f i) e = q) ∧
  ∀ e x, x ≠ e →
    (∃ i, f i x e = f i e e) ∧ (∃ i, f i e x = f i e e) ∧ (∃ i, f i x e = f i e x)

theorem tight (h : Family f) {q : ℕ} (hc : ∀ i e, q ≤ cost (f i) e)
    (sat : Fintype.card A * q + 3 = 3*(Fintype.card X + Fintype.card A)) :
    Tight f q := by
  have one (e) := collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
  have two (e) := collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
  have three (e) := collision h e (fun x => (x,e)) (fun x => (e,x)) (fun _ he => (Prod.mk.inj he).1)
  dsimp only at one two three
  constructor
  · intro i e
    by_contra he
    have tot := sum_lt_sum (s := univ) (fun j _ => hc j e)
      ⟨i,mem_univ _,lt_of_le_of_ne (hc i e) (Ne.symm he)⟩
    simp only [cost,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at tot
    have h1 := one e
    have h2 := two e
    have h3 := three e
    omega
  · intro e x hx
    have tot := sum_le_sum (s := univ) (fun j _ => hc j e)
    simp only [cost,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at tot
    have h1 := one e
    have h2 := two e
    have h3 := three e
    refine ⟨covered h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
      ?_ x hx, covered h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
      ?_ x hx, covered h e (fun x => (x,e)) (fun x => (e,x)) (fun _ he => (Prod.mk.inj he).1)
      ?_ x hx⟩ <;> dsimp only <;> omega

open OrthCost in
theorem fiber_move {m : Op X} (ha : Assoc m) (hb : Balanced m) (u v w : X) :
    Nat.card {x // m u x = m u v} ≤ Nat.card {x // m u x = m u w} := by
  have ht : m u w ∈ Row m (m u v) := by
    rw [row_eq ha hb (x := u) ⟨v,rfl⟩]
    exact ⟨w,rfl⟩
  obtain ⟨z,hz⟩ := ht
  let g : {x // m u x = m u v} → {x // m u x = m u w} := fun x =>
    ⟨m x.val z,by rw [← ha,x.property,hz]⟩
  apply Nat.card_le_card_of_injective g
  intro x y he
  have e : m x.val z = m y.val z := congrArg Subtype.val he
  have hh : y.val ∈ Row m x.val := by
    have eq := row_eq ha hb (x := x.val) (y := m x.val z) ⟨z,rfl⟩
    rw [← eq,e,row_eq ha hb (x := y.val) ⟨z,rfl⟩]
    exact self_mem ha hb _
  exact Subtype.ext (cancel ha hb u x.val (self_mem ha hb _) hh (x.property.trans y.property.symm))

omit [Fintype A] in
theorem same_row (h : Family f) (hb : ∀ i, OrthCost.Balanced (f i))
    {i j : A} {x y : X} (hne : x ≠ y) (s t : X)
    (hi : f i x s = f i y s) (hj : f j x t = f j y t) : i = j := by
  by_contra hij
  have bij := h.2 i j hij
  obtain ⟨⟨u,v⟩,he⟩ := bij.2 (s,t)
  obtain ⟨ei,ej⟩ := Prod.mk.inj he
  have ri : u ∈ OrthCost.Row (f i) s := by
    rw [← ei,OrthCost.row_eq (h.1 i) (hb i) (x := u) ⟨v,rfl⟩]
    exact OrthCost.self_mem (h.1 i) (hb i) _
  have rj : u ∈ OrthCost.Row (f j) t := by
    rw [← ej,OrthCost.row_eq (h.1 j) (hb j) (x := u) ⟨v,rfl⟩]
    exact OrthCost.self_mem (h.1 j) (hb j) _
  obtain ⟨a,ha⟩ := ri
  obtain ⟨b,hb'⟩ := rj
  have ee : (x,u) = (y,u) := bij.1 (Prod.ext
    (show f i x u = f i y u by rw [← ha,← h.1,← h.1,hi])
    (show f j x u = f j y u by rw [← hb',← h.1,← h.1,hj]))
  exact hne (Prod.mk.inj ee).1

/-- An operation cannot have two different row kernels in a family
attaining the collision bound. -/
def Rigid (f : A → Op X) : Prop :=
  ∀ i x y s t, f i x s = f i y s → f i x t = f i y t

theorem rigid (h : Family f) (hb : ∀ i, OrthCost.Balanced (f i))
    {q : ℕ} (hc : ∀ i e, q ≤ cost (f i) e)
    (sat : Fintype.card A * q + 3 = 3*(Fintype.card X + Fintype.card A)) :
    Rigid f := by
  intro i x y s t hi
  by_cases hxy : x = y
  · rw [hxy]
  have one := collision h y (fun z => (z,t)) (fun _ => (y,t)) (fun _ he => (Prod.mk.inj he).1)
  have two := collision h t (fun z => (t,z)) (fun _ => (t,t)) (fun _ he => (Prod.mk.inj he).2)
  have three := collision h t (fun z => (z,t)) (fun z => (t,z)) (fun _ he => (Prod.mk.inj he).1)
  have ht (j : A) : q ≤ Nat.card {z // f j z t = f j y t} +
      Nat.card {z // f j t z = f j t t} + Nat.card {z // f j z t = f j t z} := by
    have grow := fiber_move (OrthCost.Assoc.rev_op (h.1 j)) (OrthCost.Balanced.rev_op (hb j)) t t y
    exact (hc j t).trans (Nat.add_le_add_right (Nat.add_le_add_right grow _) _)
  have tot := sum_le_sum (s := univ) (fun j _ => ht j)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at tot
  dsimp only at one two three
  obtain ⟨j,hj⟩ := covered h y (fun z => (z,t)) (fun _ => (y,t))
    (fun _ he => (Prod.mk.inj he).1) (by dsimp only; omega) x hxy
  rw [same_row h hb hxy s t hi hj]
  exact hj

omit [Fintype A] [Fintype X] in
theorem Rigid.middle (h : Family f) (hr : Rigid f) (i : A) (e : X) (he : f i e e = e)
    (x y : X) : f i (f i x e) y = f i x y := by
  exact hr i (f i x e) x e y (by rw [h.1,he])

end Orth
