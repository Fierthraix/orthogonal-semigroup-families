import OrthGeneral

/-! A description by Rees coordinates and a test using two sets of group
differences, each computed on individual elements of the ground set. -/
namespace Orth

universe u
variable {X : Type u} {A : Type*}

structure Atlas (X : Type u) extends Chart X where
  p : R → L → G

namespace Atlas
variable (c d : Atlas X)

def op (x y : X) : X := c.d.symm (Rees.mul c.p (c.d x) (c.d y))

theorem law (x y) : c.d (c.op x y) = Rees.mul c.p (c.d x) (c.d y) :=
  c.d.apply_symm_apply _

theorem assoc (x y z : X) : c.op (c.op x y) z = c.op x (c.op y z) := by
  apply c.d.injective
  rw [law,law,law,law,Rees.associative]

def left (x : X) := ((c.d x).1,(d.d x).1)
def right (x : X) := ((c.d x).2.2,(d.d x).2.2)
def grp (x : X) := ((c.d x).2.1,(d.d x).2.1)
def twist (b : c.R × d.R) (a : c.L × d.L) := (c.p b.1 a.1,d.p b.2 a.2)

def U (b b' : c.R × d.R) : Set (c.G × d.G) :=
  {t | ∃ x z, left c d x = left c d z ∧ right c d x = b ∧ right c d z = b' ∧
    (grp c d x)⁻¹ * grp c d z = t}

def V (a a' : c.L × d.L) : Set (c.G × d.G) :=
  {s | ∃ y w, right c d y = right c d w ∧ left c d y = a ∧ left c d w = a' ∧
    grp c d y * (grp c d w)⁻¹ = s}

def Test : Prop :=
  ∀ b b' a a' t, t ∈ U c d b b' → ∀ s, s ∈ V c d a a' →
    t = twist c d b a * s * (twist c d b' a')⁻¹ →
    b = b' ∧ a = a' ∧ t = 1 ∧ s = 1

theorem joint_inj {x z : X} (l : left c d x = left c d z)
    (r : right c d x = right c d z) (g : grp c d x = grp c d z) : x = z :=
  c.d.injective (Prod.ext (Prod.mk.inj l).1
    (Prod.ext (Prod.mk.inj g).1 (Prod.mk.inj r).1))

theorem joint (x y z w : X) :
    (c.op x y = c.op z w ∧ d.op x y = d.op z w) ↔
    left c d x = left c d z ∧ right c d y = right c d w ∧
    (grp c d x)⁻¹ * grp c d z =
      twist c d (right c d x) (left c d y) * (grp c d y * (grp c d w)⁻¹) *
        (twist c d (right c d z) (left c d w))⁻¹ := by
  rw [← c.d.injective.eq_iff,← d.d.injective.eq_iff,law,law,law,law]
  simp only [Rees.mul,left,right,grp,twist,Prod.mk.injEq,Prod.inv_mk,Prod.mk_mul_mk,
    ← mul_assoc,inv_mul_eq_iff_eq_mul]
  simp only [eq_mul_inv_iff_mul_eq]
  constructor
  · rintro ⟨⟨a,b,c'⟩,d',e,f⟩
    exact ⟨⟨a,d'⟩,⟨c',f⟩,b.symm,e.symm⟩
  · rintro ⟨⟨a,d'⟩,⟨c',f⟩,b,e⟩
    exact ⟨⟨a,b.symm,c'⟩,d',e.symm,f⟩

theorem test_iff [Finite X] : Pair c.op d.op ↔ Test c d := by
  constructor
  · rintro h b b' a a' t ⟨x,z,l,rfl,rfl,rfl⟩ s ⟨y,w,r,rfl,rfl,rfl⟩ e
    have eq := (joint c d x y z w).mpr ⟨l,r,e⟩
    have u : (x,y) = (z,w) := h.1 (Prod.ext eq.1 eq.2)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    simp
  · intro h
    apply Function.Injective.bijective_of_finite
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    obtain ⟨l,r,q⟩ := (joint c d x y z w).mp (Prod.mk.inj e)
    obtain ⟨b,a,t,s⟩ := h _ _ _ _ _ ⟨x,z,l,rfl,rfl,rfl⟩ _ ⟨y,w,r,rfl,rfl,rfl⟩ q
    exact Prod.ext (joint_inj c d l b (inv_mul_eq_one.mp t)) (joint_inj c d a r (mul_inv_eq_one.mp s))

end Atlas

def Presented (f : A → Op X) : Prop :=
  ∃ d : A → Atlas X, f = (fun i => (d i).op) ∧ ∀ i j, i ≠ j → Atlas.Test (d i) (d j)

theorem classification [Fintype X] [Nonempty X] [Fintype A] (hm : 1 < Fintype.card A)
    (f : A → Op X) : Family f ↔ Presented f := by
  constructor
  · intro h
    have ex (i : A) : ∃ c : Atlas X, f i = c.op := by
      have a : OrthCost.Assoc (f i) := h.1 i
      have b := balanced h hm i
      obtain ⟨e,he⟩ := cell_idem a b
      obtain ⟨grp,d,P,hP⟩ := full_coordinates a b e he
      refine ⟨⟨⟨_,_,_,grp,d⟩,P⟩,?_⟩
      funext x y
      apply d.injective
      exact (hP x y).trans (d.apply_symm_apply _).symm
    choose c hc using ex
    refine ⟨c,funext hc,?_⟩
    intro i j hij
    apply (Atlas.test_iff _ _).mp
    rw [← hc i,← hc j]
    exact h.2 _ _ hij
  · rintro ⟨d,rfl,hd⟩
    exact ⟨fun i => (d i).assoc, fun i j he => (Atlas.test_iff _ _).mpr (hd i j he)⟩

end Orth

