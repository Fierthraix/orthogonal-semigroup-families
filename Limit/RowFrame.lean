import Blocking
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Build associative operations on the dual of the space of row vectors. -/
namespace Orth.Asy
open Module
noncomputable section

structure Frame (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  T : Submodule F V
  B : V
  C : V
  free : ∀ u v : F, u • B + v • C ∈ T → u = 0 ∧ v = 0
  spans : ∀ x : V, ∃ u v : F, x - (u • B + v • C) ∈ T

namespace Frame
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] (i j : Frame F V)

abbrev W := i.T × F × F

def read : i.W →ₗ[F] V where
  toFun w := w.1.val + (w.2.1 • i.B + w.2.2 • i.C)
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add,mul_smul]

theorem bij : Function.Bijective i.read := by
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨⟨x,hx⟩,u,v⟩ h
    change x + (u • i.B + v • i.C) = 0 at h
    obtain ⟨rfl,rfl⟩ := i.free u v ((eq_neg_of_add_eq_zero_right h).symm ▸ i.T.neg_mem hx)
    simp at h
    subst x
    rfl
  · intro x
    obtain ⟨u,v,h⟩ := i.spans x
    exact ⟨(⟨_,h⟩,u,v),sub_add_cancel _ _⟩

def coords := (LinearEquiv.ofBijective i.read i.bij).symm

def pack (X Y Z : Dual F V) : Dual F V where
  toFun x := X (i.coords x).1.val + ((i.coords x).2.1 * Y i.B + (i.coords x).2.2 * Z i.C)
  map_add' := by intros; simp [add_mul]; abel
  map_smul' := by intros; simp [smul_eq_mul]; ring

theorem test (X Y Z : Dual F V) (w : i.W) :
    i.pack X Y Z (i.read w) = X w.1.val + (w.2.1 * Y i.B + w.2.2 * Z i.C) := by
  have h : i.coords (i.read w) = w := (LinearEquiv.ofBijective i.read i.bij).symm_apply_apply _
  simp [pack,h]

theorem atT (X Y Z : Dual F V) {t : V} (ht : t ∈ i.T) : i.pack X Y Z t = X t := by
  simpa [read] using i.test X Y Z (⟨t,ht⟩,0,0)

@[simp] theorem atB (X Y Z : Dual F V) : i.pack X Y Z i.B = Y i.B := by
  simpa [read] using i.test X Y Z (0,1,0)

@[simp] theorem atC (X Y Z : Dual F V) : i.pack X Y Z i.C = Z i.C := by
  simpa [read] using i.test X Y Z (0,0,1)

theorem equal {x y : Dual F V} (ht : ∀ t ∈ i.T, x t = y t)
    (hb : x i.B = y i.B) (hc : x i.C = y i.C) : x = y := by
  ext z
  obtain ⟨⟨t,b,c⟩,rfl⟩ := i.bij.2 z
  simp [read,hb,hc,ht _ t.property]

def op : Fin 3 → Op (Dual F V)
  | 0 => fun x y => i.pack x y (x+y)
  | 1 => fun x y => i.pack (x+y) x y
  | 2 => fun x y => i.pack y (x+y) x

theorem assoc (n : Fin 3) : OrthCost.Assoc (i.op n) := by
  intro x y z
  fin_cases n <;> apply i.equal
  all_goals first | (intro t ht; simp [op,i.atT _ _ _ ht,add_assoc]) | simp [op,add_assoc]

def Hit (X Y Z : Dual F V) := (∀ t ∈ i.T, X t = 0) ∧ Y i.B = 0 ∧ Z i.C = 0

theorem hit {x y z a b c : Dual F V} (h : i.pack x y z = i.pack a b c) :
    i.Hit (x-a) (y-b) (z-c) := by
  refine ⟨fun t ht => ?_,?_,?_⟩
  · rw [LinearMap.sub_apply,← i.atT x y z ht,h,i.atT _ _ _ ht,sub_self]
  · rw [LinearMap.sub_apply,← i.atB x y z,h,i.atB,sub_self]
  · rw [LinearMap.sub_apply,← i.atC x y z,h,i.atC,sub_self]


def rotated (n : Fin 3) (X Y Z : Dual F V) : Prop :=
  match n with
  | 0 => i.Hit X Y Z
  | 1 => i.Hit Z X Y
  | 2 => i.Hit Y Z X

theorem collide (n : Fin 3) {x y u v : Dual F V} (he : i.op n x y = i.op n u v) :
    i.rotated n (x-u) (y-v) (-((x-u)+(y-v))) := by
  have ht : x+y-(u+v) = x-u+(y-v) := by abel
  fin_cases n <;> simp only [op] at he <;>
    simpa only [rotated,Hit,ht,LinearMap.neg_apply,neg_eq_zero] using i.hit he

private theorem swap_sub {a b c d : V} (h : a - b = c - d) : a - c = b - d := by
  rw [← sub_eq_zero]
  calc
    _ = (a-b)-(c-d) := by abel
    _ = 0 := sub_eq_zero.mpr h

variable [Finite V]

private theorem orth {W : Type} [AddCommGroup W] (e : W ≃ V × V)
    (a b c : W → V)
    (ha : ∀ w w', a (w-w') = a w - a w')
    (hb : ∀ w w', b (w-w') = b w - b w')
    (hc : ∀ w w', c (w-w') = c w - c w')
    (ker : ∀ w, a w = c w → b w = c w → w = 0)
    {X Y Z : Dual F V} (hs : X+Y+Z=0) (hX : ∀ w, X (a w) = 0)
    (hY : ∀ w, Y (b w) = 0) (hZ : ∀ w, Z (c w) = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  let f (p : V × V) := (a (e.symm p) - c (e.symm p), b (e.symm p) - c (e.symm p))
  have inj : Function.Injective f := by
    intro p q h
    apply e.symm.injective
    apply sub_eq_zero.mp
    apply ker
    · rw [ha,hc]; exact swap_sub (Prod.mk.inj h).1
    · rw [hb,hc]; exact swap_sub (Prod.mk.inj h).2
  have vanish (x y : V) : X x + Y y = 0 := by
    obtain ⟨p,hp⟩ := inj.bijective_of_finite.2 (x,y)
    have ht := congrArg (fun l : Dual F V => l (c (e.symm p))) hs
    simp only [LinearMap.add_apply,hZ,add_zero,LinearMap.zero_apply] at ht
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
    rw [← h₁,← h₂,map_sub,map_sub,hX,hY,zero_sub,zero_sub,← neg_add,ht,neg_zero]
  have hx : X = 0 := by ext x; simpa using vanish x 0
  have hy : Y = 0 := by ext y; simpa using vanish 0 y
  exact ⟨hx,hy,by simpa [hx,hy] using hs⟩


theorem aligned_zero (sk : ∀ x, x ∈ i.T → x ∈ j.T → x = 0)
    (skd : ∀ u v s t : F, u • i.B + v • i.C = s • j.B + t • j.C → u • i.B + v • i.C = 0)
    {X Y Z : Dual F V} (hs : X+Y+Z = 0) (hi : i.Hit X Y Z) (hj : j.Hit X Y Z) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  let e := Equiv.prodCongr (Equiv.ofBijective _ i.bij) (Equiv.ofBijective _ j.bij)
  let a (w : i.W × j.W) := w.1.1.val - w.2.1.val
  let b (w : i.W × j.W) := w.1.2.1 • i.B - w.2.2.1 • j.B
  let c (w : i.W × j.W) := w.1.2.2 • i.C - w.2.2.2 • j.C
  apply orth e a b c _ _ _ _ hs
  · intro w; simp [a,hi.1 _ w.1.1.property,hj.1 _ w.2.1.property]
  · intro w; simp [b,hi.2.1,hj.2.1]
  · intro w; simp [c,hi.2.2,hj.2.2]
  · intros; simp [a]; abel
  · intros; simp [b,sub_smul]; abel
  · intros; simp [c,sub_smul]; abel
  · rintro ⟨⟨l,u,v⟩,r,s,t⟩ h₁ h₂
    simp only [a,b,c] at h₁ h₂
    have hh : u • i.B + (-v) • i.C = s • j.B + (-t) • j.C := by
      rw [neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg]
      exact swap_sub h₂
    have h₃ := skd _ _ _ _ hh
    obtain ⟨hu,hv⟩ := i.free u (-v) (h₃.symm ▸ i.T.zero_mem)
    obtain ⟨hu',hv'⟩ := j.free s (-t) ((hh.symm.trans h₃).symm ▸ j.T.zero_mem)
    simp only [neg_eq_zero] at hv hv'
    simp only [hv,hv',zero_smul,sub_zero,sub_eq_zero] at h₁
    have hh' := sk _ l.property (h₁.symm ▸ r.property)
    have hl : l = 0 := Subtype.ext hh'
    have hr : r = 0 := Subtype.ext (h₁.symm.trans hh')
    subst l r u v s t
    rfl


theorem mixed_zero (R : V →ₗ[F] V →ₗ[F] F)
    (pi : ∀ x, x ∈ i.T ↔ R i.B x = 0 ∧ R i.C x = 0)
    (pj : ∀ x, x ∈ j.T ↔ R x j.B = 0 ∧ R x j.C = 0)
    (a : R i.C i.B = 0) (b : R j.C j.B = 0) (hbs : IsSquare (R i.B i.B))
    (hbn : R i.B i.B ≠ 0) (hcn : ¬ IsSquare (R j.C j.C))
    (ex : j.B ∉ i.T) (ey : i.C ∉ j.T)
    {X Y Z : Dual F V} (hs : X+Y+Z = 0) (hi : i.Hit X Y Z) (hj : j.Hit Z X Y) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  let e := Equiv.prodCongr (Equiv.ofBijective _ i.bij) (Equiv.ofBijective _ j.bij)
  let A (w : i.W × j.W) := w.1.1.val + w.2.2.1 • j.B
  let B (w : i.W × j.W) := w.1.2.1 • i.B + w.2.2.2 • j.C
  let C (w : i.W × j.W) := w.2.1.val + w.1.2.2 • i.C
  apply orth e A B C _ _ _ _ hs
  · intro w; simp [A,hi.1 _ w.1.1.property,hj.2.1]
  · intro w; simp [B,hi.2.1,hj.2.2]
  · intro w; simp [C,hj.1 _ w.2.1.property,hi.2.2]
  · intros; simp [A,sub_smul]; abel
  · intros; simp [B,sub_smul]; abel
  · intros; simp [C,sub_smul]; abel
  · rintro ⟨⟨l,u,v⟩,r,s,t⟩ h₁ h₂
    simp only [A,B,C] at h₁ h₂
    have h₃ := h₂.trans h₁.symm
    obtain ⟨hl,hl'⟩ := (pi _).mp l.property
    obtain ⟨hr,hr'⟩ := (pj _).mp r.property
    have h₄ := congrArg (R i.B) h₃
    have h₅ := congrArg (R i.C) h₃
    have h₆ := congrArg (R.flip j.B) h₂
    have h₇ := congrArg (R.flip j.C) h₂
    simp only [map_add,map_smul,LinearMap.flip_apply,
      smul_eq_mul,hl,hl',hr,hr',a,b,mul_zero,zero_add,add_zero] at h₄ h₅ h₆ h₇
    obtain ⟨rfl,rfl⟩ := Blocking.eliminate hbn hbs hcn
      (fun hc ha => ex ((pi _).mpr ⟨ha,hc⟩)) (fun hc hd => ey ((pj _).mpr ⟨hc,hd⟩))
      h₄ h₅ h₆ h₇
    simp only [zero_smul,add_zero] at h₂ h₃
    have left : s = 0 := by
      by_contra hn
      have hv : s • j.B ∈ i.T := (eq_neg_of_add_eq_zero_right h₃.symm).symm ▸ i.T.neg_mem l.property
      exact ex (by simpa [smul_smul,hn] using i.T.smul_mem s⁻¹ hv)
    have right : v = 0 := by
      by_contra hn
      have hv : v • i.C ∈ j.T := (eq_neg_of_add_eq_zero_right h₂.symm).symm ▸ j.T.neg_mem r.property
      exact ey (by simpa [smul_smul,hn] using j.T.smul_mem v⁻¹ hv)
    simp only [left,right,zero_smul,add_zero] at h₂ h₃
    have el : l = 0 := Subtype.ext h₃.symm
    have er : r = 0 := Subtype.ext h₂.symm
    subst l r s v
    rfl


variable [Finite F]

omit [Finite V] [Finite F] in
private theorem roll (X Y Z : Dual F V) (h : X+Y+Z=0) : Z+X+Y=0 := by
  rw [add_assoc,add_comm Z,h]

private theorem pair_test (n m : Fin 3)
    (s : ∀ X Y Z, X+Y+Z = 0 → i.rotated n X Y Z → j.rotated m X Y Z → X = 0 ∧ Y = 0) :
    Pair (i.op n) (j.op m) := by
  let _ : Finite (Dual F V) := Finite.of_injective (fun l : Dual F V => (l : V → F))
    (fun _ _ h => LinearMap.ext (congrFun h))
  apply Function.Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  obtain ⟨h,h'⟩ := s _ _ _ (add_neg_cancel _) (i.collide n (Prod.mk.inj he).1)
    (j.collide m (Prod.mk.inj he).2)
  exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h')

theorem aligned (n : Fin 3) (sk : ∀ x, x ∈ i.T → x ∈ j.T → x = 0)
    (skd : ∀ u v s t : F, u • i.B + v • i.C = s • j.B + t • j.C → u • i.B + v • i.C = 0) :
    Pair (i.op n) (j.op n) := by
  apply pair_test
  intro X Y Z h h₁ h₂
  have h' := roll _ _ _ h
  have h'' := roll _ _ _ h'
  fin_cases n
  · have t := aligned_zero i j sk skd h h₁ h₂
    exact ⟨t.1,t.2.1⟩
  · have t := aligned_zero i j sk skd h' h₁ h₂
    exact t.2
  · have t := aligned_zero i j sk skd h'' h₁ h₂
    exact ⟨t.2.2,t.1⟩

theorem mixed (n : Fin 3) (R : V →ₗ[F] V →ₗ[F] F)
    (pi : ∀ x, x ∈ i.T ↔ R i.B x = 0 ∧ R i.C x = 0)
    (pj : ∀ x, x ∈ j.T ↔ R x j.B = 0 ∧ R x j.C = 0)
    (a : R i.C i.B = 0) (b : R j.C j.B = 0) (hbs : IsSquare (R i.B i.B))
    (hbn : R i.B i.B ≠ 0) (hcn : ¬ IsSquare (R j.C j.C))
    (ex : j.B ∉ i.T) (ey : i.C ∉ j.T) :
    Pair (i.op n) (j.op (n+1)) := by
  apply pair_test
  intro X Y Z h h₁ h₂
  have h' := roll _ _ _ h
  have h'' := roll _ _ _ h'
  fin_cases n
  · have t := mixed_zero i j R pi pj a b hbs hbn hcn ex ey h h₁ h₂
    exact ⟨t.1,t.2.1⟩
  · have t := mixed_zero i j R pi pj a b hbs hbn hcn ex ey h' h₁ h₂
    exact t.2
  · have t := mixed_zero i j R pi pj a b hbs hbn hcn ex ey h'' h₁ h₂
    exact ⟨t.2.2,t.1⟩

end Frame
end
end Orth.Asy
