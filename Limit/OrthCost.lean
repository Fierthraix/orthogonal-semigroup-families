import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.MinimalAxioms

/-!
Local collision bound for Problem 15.7 of arXiv:2608.25092.
A balanced associative operation on p² points has three unavoidable
types of collision through each diagonal cell. We use principal ideals
directly, without a representation theorem for finite simple semigroups.
-/

namespace OrthCost

open Function Finset

variable {X : Type*}

def Balanced (f : X → X → X) : Prop :=
  ∀ z, Nat.card {a : X × X // f a.1 a.2 = z} = Nat.card X

def Assoc (f : X → X → X) : Prop :=
  ∀ x y z, f (f x y) z = f x (f y z)

def rev (f : X → X → X) (x y : X) := f y x

theorem Assoc.rev_op {f : X → X → X} (h : Assoc f) : Assoc (rev f) :=
  fun x y z => (h z y x).symm

theorem Balanced.rev_op {f : X → X → X} (h : Balanced f) : Balanced (rev f) := by
  intro z
  rw [← h z]
  exact Nat.card_congr
    { toFun := fun a => ⟨a.val.swap, a.property⟩
      invFun := fun a => ⟨a.val.swap, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev Row (f : X → X → X) (x : X) := Set.range (f x)
abbrev Fiber (f : X → X → X) (x : X) := {y // f x y = f x x}
abbrev CenterAt (f : X → X → X) (x : X) := {y // f y x = f x y}

variable [Fintype X] {f : X → X → X}

/-- The preimage of a principal right ideal R under multiplication
contains R × X. Balance forces equality by counting. -/
theorem back (ha : Assoc f) (hb : Balanced f) {x y z : X}
    (h : f x y ∈ Row f z) : x ∈ Row f z := by
  classical
  let R := univ.image (f z)
  let T := univ.filter fun a : X × X => f a.1 a.2 ∈ R
  have hr (a : X) : a ∈ R ↔ a ∈ Row f z := by
    simp [R, Row, Set.mem_range]
  have eq : R ×ˢ univ = T := by
    apply eq_of_subset_of_card_le
    · rintro ⟨u,v⟩ huv
      obtain ⟨w,hw⟩ := (hr u).mp (mem_product.mp huv).1
      exact mem_filter.mpr ⟨mem_univ _, (hr _).mpr ⟨f w v, (ha z w v).symm.trans
        (congrArg (fun a => f a v) hw)⟩⟩
    · have hc (t : X) :
          (univ.filter fun a : X × X => f a.1 a.2 = t).card = Fintype.card X := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hb, Nat.card_eq_fintype_card]
      unfold T
      rw [← sum_card_fiberwise_eq_card_filter univ R (fun a : X × X => f a.1 a.2),
        card_product]
      simp [hc, sum_const]
  have he : (x,y) ∈ T := mem_filter.mpr ⟨mem_univ _, (hr _).mpr h⟩
  rw [← eq] at he
  exact (hr x).mp (mem_product.mp he).1

theorem self_mem (ha : Assoc f) (hb : Balanced f) (x : X) : x ∈ Row f x :=
  back ha hb (y := x) ⟨x,rfl⟩

theorem row_eq (ha : Assoc f) (hb : Balanced f) {x y : X}
    (h : y ∈ Row f x) : Row f y = Row f x := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,hv⟩ := back ha hb (x := x) (y := u) (self_mem ha hb _)
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨f u s, (ha x u s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨f v s, (ha _ v s).symm.trans (congrArg (fun a => f a s) hv)⟩

private def translate (f : X → X → X) (x y : X) : Row f y → Row f x :=
  fun t => ⟨f x t.val, t.val, rfl⟩

/-- Each left translation carries every principal right ideal onto
the right ideal of the multiplier. -/
private theorem onto (ha : Assoc f) (hb : Balanced f) (x y : X) :
    Surjective (translate f x y) := by
  rintro ⟨z,hz⟩
  rw [← row_eq ha hb (x := x) (y := f x y) ⟨y,rfl⟩] at hz
  obtain ⟨t,rfl⟩ := hz
  exact ⟨⟨f y t,t,rfl⟩,Subtype.ext (ha x y t).symm⟩

theorem cancel (ha : Assoc f) (hb : Balanced f) (x y : X)
    {u v : X} (hu : u ∈ Row f y) (hv : v ∈ Row f y) (he : f x u = f x v) :
    u = v := by
  have ht : Bijective (translate f x y) :=
    (Nat.bijective_iff_surjective_and_card _).mpr
      ⟨onto ha hb x y, le_antisymm (Nat.card_le_card_of_surjective _ (onto ha hb y x))
        (Nat.card_le_card_of_surjective _ (onto ha hb x y))⟩
  exact congrArg Subtype.val (@ht.1 ⟨u,hu⟩ ⟨v,hv⟩ (Subtype.ext he))

/-- Multiplication identifies a fiber of a row times the row image with X.
Each member of the fiber represents its own principal right ideal. -/
theorem factor (ha : Assoc f) (hb : Balanced f) (e : X) :
    Nat.card (Fiber f e) * Nat.card (Row f e) = Nat.card X := by
  let g : Fiber f e × Row f e → X := fun a => f a.1.val a.2.val
  have hg : Bijective g := by
    constructor
    · rintro ⟨⟨b,hb'⟩,⟨u,hu⟩⟩ ⟨⟨c,hc'⟩,⟨v,hv⟩⟩ he
      change f b u = f c v at he
      have heq : Row f b = Row f c :=
        (row_eq ha hb (x := b) (y := f b u) ⟨u,rfl⟩).symm.trans
          (row_eq ha hb (x := c) (y := f b u) ⟨v,he.symm⟩)
      have hc : c ∈ Row f b := heq.symm ▸ self_mem ha hb c
      have hbc := cancel ha hb e b (self_mem ha hb b) hc (hb'.trans hc'.symm)
      subst c
      exact Prod.ext rfl (Subtype.ext (cancel ha hb b e hu hv he))
    · intro x
      obtain ⟨b,he⟩ := onto ha hb e x ⟨f e e,e,rfl⟩
      have hbx : x ∈ Row f b.val := by
        rw [row_eq ha hb b.property]
        exact self_mem ha hb x
      obtain ⟨v,hv⟩ := onto ha hb b.val e ⟨x,hbx⟩
      exact ⟨(⟨b.val,congrArg Subtype.val he⟩,v),congrArg Subtype.val hv⟩
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective g hg)

theorem latin_comm {Y : Type*} [Finite Y] {p : ℕ} (hp : Nat.Prime p)
    (hs : Nat.card Y = p ∨ Nat.card Y = p^2) (op : Y → Y → Y)
    (ha : Assoc op) (hl : ∀ a, Injective (op a)) (hr : ∀ a, Injective (fun b => op b a))
    (x y : Y) : op x y = op y x := by
  obtain ⟨u,hu⟩ := (hr x).bijective_of_finite.2 x
  change op u x = x at hu
  have hleft (a : Y) : op u a = a := by
    obtain ⟨b,rfl⟩ := (hl x).bijective_of_finite.2 a
    rw [← ha, hu]
  choose inv hinv using fun a => (hr a).bijective_of_finite.2 u
  let _ : Mul Y := ⟨op⟩
  let _ : One Y := ⟨u⟩
  let _ : Inv Y := ⟨inv⟩
  let _ : Group Y := Group.ofLeftAxioms ha hleft hinv
  let _ : Fact p.Prime := ⟨hp⟩
  have hcomm : IsMulCommutative Y := by
    rcases hs with h | h
    · exact (isCyclic_of_prime_card h).isMulCommutative
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq h
  exact hcomm.is_comm.comm x y

/-- If the opposite principal ideal is all of X, this right ideal is a
group. For cardinality p or p² it is abelian and centralizes e. -/
theorem center_bound (ha : Assoc f) (hb : Balanced f) (e : X)
    {p : ℕ} (hp : Nat.Prime p)
    (hs : Nat.card (Row f e) = p ∨ Nat.card (Row f e) = p^2)
    (hfull : Nat.card (Row (rev f) e) = Nat.card X) :
    Nat.card (Row f e) ≤ Nat.card (CenterAt f e) := by
  have hall (x : X) : x ∈ Row (rev f) e := by
    have he : Bijective (@Subtype.val X (fun a => a ∈ Row (rev f) e)) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hfull⟩
    obtain ⟨y,rfl⟩ := he.2 x
    exact y.property
  let op (x y : Row f e) : Row f e :=
    ⟨f x.val y.val, (Set.ext_iff.mp (row_eq ha hb x.property) _).mp ⟨y.val,rfl⟩⟩
  have hA : Assoc op := fun x y z => Subtype.ext (ha _ _ _)
  have hl (x : Row f e) : Injective (op x) := by
    intro y z he
    exact Subtype.ext (cancel ha hb x.val e y.property z.property (congrArg Subtype.val he))
  have hr (x : Row f e) : Injective (fun y => op y x) := by
    intro y z he
    exact Subtype.ext (cancel ha.rev_op hb.rev_op x.val e (hall _) (hall _)
      (congrArg Subtype.val he))
  let g (x : Row f e) : CenterAt f e :=
    ⟨x.val,congrArg Subtype.val
      (latin_comm hp hs op hA hl hr x ⟨e,self_mem ha hb e⟩)⟩
  exact Nat.card_le_card_of_injective g
    (fun _ _ he => Subtype.ext (congrArg (fun z : CenterAt f e => z.val) he))

private theorem factors {p a b : ℕ} (hp : Nat.Prime p) (h : a * b = p^2) :
    (a = 1 ∧ b = p^2) ∨ (a = p ∧ b = p) ∨ (a = p^2 ∧ b = 1) := by
  obtain ⟨i,hi,hpow⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p^2 from ⟨b,h.symm⟩)
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0, pow_zero] at hpow
    exact .inl ⟨hpow, by rwa [hpow, one_mul] at h⟩
  · rw [h1, pow_one] at hpow
    rw [hpow, pow_two] at h
    exact .inr (.inl ⟨hpow,Nat.eq_of_mul_eq_mul_left hp.pos h⟩)
  · rw [h2] at hpow
    rw [hpow] at h
    exact .inr (.inr ⟨hpow, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (by rwa [mul_one])⟩)

/-- A small fiber forces the opposite principal ideal to be the whole
set. Then either the other fiber is large or we use commutativity. -/
private theorem small {p : ℕ} (hp : Nat.Prime p) (hn : Nat.card X = p^2)
    (ha : Assoc f) (hb : Balanced f) (e : X)
    (hs : Nat.card (Fiber (rev f) e) < p) :
    2*p+1 ≤ Nat.card (Fiber (rev f) e) + Nat.card (Fiber f e) + Nat.card (CenterAt f e) := by
  have hsq : 2*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hp.two_le
  have hh := factors hp ((factor ha.rev_op hb.rev_op e).trans hn)
  have hfull : Nat.card (Row (rev f) e) = Nat.card X := by omega
  rcases factors hp ((factor ha hb e).trans hn) with ⟨_,hr⟩ | ⟨_,hr⟩ | ⟨_,_⟩
  · have h := center_bound ha hb e hp (.inr hr) hfull
    omega
  · have h := center_bound ha hb e hp (.inl hr) hfull
    omega
  · omega

/-- The three collision classes of the diagonal cell (e,e) have total
size at least 2p+1, with multiplicity and including the diagonal itself. -/
theorem cost {p : ℕ} (hp : Nat.Prime p) (hn : Nat.card X = p^2)
    (f : X → X → X) (ha : ∀ x y z, f (f x y) z = f x (f y z))
    (hbal : ∀ z, Nat.card {a : X × X // f a.1 a.2 = z} = Nat.card X) (e : X) :
    2*p+1 ≤ Nat.card {x // f x e = f e e} + Nat.card {x // f e x = f e e} +
      Nat.card {x // f x e = f e x} := by
  change 2*p+1 ≤ Nat.card (Fiber (rev f) e) + Nat.card (Fiber f e) + Nat.card (CenterAt f e)
  by_cases h : Nat.card (Fiber (rev f) e) < p
  · exact small hp hn ha hbal e h
  by_cases h' : Nat.card (Fiber f e) < p
  · have hc : Nat.card (CenterAt (rev f) e) = Nat.card (CenterAt f e) :=
      Nat.card_congr
        { toFun := fun a => ⟨a.val,a.property.symm⟩
          invFun := fun a => ⟨a.val,a.property.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hbound := small hp hn (Assoc.rev_op ha) (Balanced.rev_op hbal) e h'
    rw [hc, Nat.add_comm (Nat.card (Fiber (rev (rev f)) e))] at hbound
    exact hbound
  have hpos : 0 < Nat.card (CenterAt f e) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  omega

end OrthCost
