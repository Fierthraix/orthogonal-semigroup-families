import Orth
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! A symmetric bilinear construction for three cyclically related laws per plane. -/
namespace Orth.Polar
noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Form (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  dot : V → V → F
  sym : ∀ x y, dot x y = dot y x
  add : ∀ x y z, dot x (y + z) = dot x y + dot x z
  scale : ∀ x y (a : F), dot x (a • y) = a * dot x y

variable {P : Form F V}

@[simp] theorem Form.zero (P : Form F V) (x : V) : P.dot x 0 = 0 := by
  simpa using P.scale x 0 0

@[simp] theorem Form.neg (P : Form F V) (x y : V) : P.dot x (-y) = - P.dot x y := by
  simpa using P.scale x y (-1)

@[simp] theorem Form.sub (P : Form F V) (x y z : V) :
    P.dot x (y - z) = P.dot x y - P.dot x z := by
  rw [sub_eq_add_neg,P.add,P.neg,sub_eq_add_neg]

structure Frame (P : Form F V) where
  B : V
  C : V
  perp : P.dot B C = 0
  bne : P.dot B B ≠ 0
  cne : P.dot C C ≠ 0

namespace Frame

variable (i : Frame P)

def head (x : V) := P.dot i.B x / P.dot i.B i.B
def tail (x : V) := P.dot i.C x / P.dot i.C i.C
def heavy (x : V) := x - (i.head x • i.B + i.tail x • i.C)

@[simp] theorem head_heavy (x : V) : P.dot i.B (i.heavy x) = 0 := by
  rw [heavy,P.sub,P.add,P.scale,P.scale,i.perp,mul_zero,add_zero,head,
    div_mul_cancel₀ _ i.bne,sub_self]

@[simp] theorem tail_heavy (x : V) : P.dot i.C (i.heavy x) = 0 := by
  rw [heavy,P.sub,P.add,P.scale,P.scale,P.sym i.C i.B,i.perp,mul_zero,zero_add,
    tail,div_mul_cancel₀ _ i.cne,sub_self]

def assemble (x y z : V) := i.heavy x + (i.head y • i.B + i.tail z • i.C)

@[simp] theorem first (x y z : V) : i.head (i.assemble x y z) = i.head y := by
  rw [head,assemble,P.add,i.head_heavy,zero_add,P.add,P.scale,P.scale,
    i.perp,mul_zero,add_zero,mul_div_cancel_right₀ _ i.bne]

@[simp] theorem last (x y z : V) : i.tail (i.assemble x y z) = i.tail z := by
  rw [tail,assemble,P.add,i.tail_heavy,zero_add,P.add,P.scale,P.scale,
    P.sym i.C i.B,i.perp,mul_zero,zero_add,mul_div_cancel_right₀ _ i.cne]

@[simp] theorem main (x y z : V) : i.heavy (i.assemble x y z) = i.heavy x := by
  rw [heavy,first,last,assemble,add_sub_cancel_right]

@[simp] theorem head_add (x y : V) : i.head (x+y) = i.head x + i.head y := by
  simp only [head,P.add,add_div]

@[simp] theorem tail_add (x y : V) : i.tail (x+y) = i.tail x + i.tail y := by
  simp only [tail,P.add,add_div]

@[simp] theorem heavy_add (x y : V) : i.heavy (x+y) = i.heavy x + i.heavy y := by
  simp only [heavy,head_add,tail_add,add_smul]
  abel

@[simp] theorem heavy_neg (x : V) : i.heavy (-x) = - i.heavy x := by
  simp only [heavy,head,tail,P.neg,neg_div,neg_smul]
  abel

theorem identify {x y : V} (a : i.heavy x = i.heavy y)
    (b : i.head x = i.head y) (c : i.tail x = i.tail y) : x = y := by
  rw [heavy,heavy,b,c] at a
  exact sub_left_inj.mp a

def op : Fin 3 → Op V
  | 0 => fun x y => i.assemble x y (x+y)
  | 1 => fun x y => i.assemble (x+y) x y
  | 2 => fun x y => i.assemble y (x+y) x

theorem assoc (n : Fin 3) (x y z : V) :
    i.op n (i.op n x y) z = i.op n x (i.op n y z) := by
  fin_cases n <;> apply i.identify <;> simp [op,add_assoc]

def Hit (x y z : V) : Prop := i.heavy x = 0 ∧ P.dot i.B y = 0 ∧ P.dot i.C z = 0

theorem hit {x y z x' y' z' : V} (h : i.assemble x y z = i.assemble x' y' z') :
    i.Hit (x-x') (y-y') (z-z') := by
  have a := congrArg i.heavy h
  have b := congrArg i.head h
  have c := congrArg i.tail h
  rw [main,main] at a
  rw [first,first,head,head,div_left_inj₀ i.bne] at b
  rw [last,last,tail,tail,div_left_inj₀ i.cne] at c
  exact ⟨by rw [sub_eq_add_neg,heavy_add,heavy_neg,a,add_neg_cancel],
         by rw [P.sub,b,sub_self],by rw [P.sub,c,sub_self]⟩

theorem unpack {x : V} (h : i.heavy x = 0) :
    ∃ u v : F, x = u • i.B + v • i.C := ⟨_,_,sub_eq_zero.mp h⟩


/-- The essential mixed-rotation calculation. -/
private theorem gram {a b c d q r u v s t : F}
    (hq : q ≠ 0) (hs : IsSquare q) (hr : ¬IsSquare r)
    (ha : c = 0 → a ≠ 0) (hd : c = 0 → d ≠ 0)
    (h₁ : u*a+v*c = 0) (h₂ : s*c+t*d = 0)
    (h₃ : u*q+(s*a+t*b) = 0) (h₄ : (u*b+v*d)+t*r = 0) :
    u = 0 ∧ v = 0 ∧ s = 0 ∧ t = 0 := by
  by_cases hc : c = 0
  · have hu : u = 0 := (mul_eq_zero.mp (by simpa [hc] using h₁ : u*a = 0)).resolve_right (ha hc)
    have ht : t = 0 := (mul_eq_zero.mp (by simpa [hc] using h₂ : t*d = 0)).resolve_right (hd hc)
    simp only [hu,ht,zero_mul,add_zero,zero_add] at h₃ h₄
    exact ⟨hu,(mul_eq_zero.mp h₄).resolve_right (hd hc),
      (mul_eq_zero.mp h₃).resolve_right (ha hc),ht⟩
  have h₅ : u*q*c - t*(a*d-b*c) = 0 := by linear_combination c*h₃ - a*h₂
  have h₆ : t*r*c - u*(a*d-b*c) = 0 := by linear_combination c*h₄ - d*h₁
  have det : (a*d-b*c)^2 - q*c^2*r ≠ 0 := by
    intro he
    have heq : r = (a*d-b*c)^2 / (q*c^2) := by
      rw [eq_div_iff (mul_ne_zero hq (pow_ne_zero _ hc)),mul_comm]
      exact (sub_eq_zero.mp he).symm
    exact hr (heq.symm ▸ (IsSquare.sq _).div (hs.mul (IsSquare.sq c)))
  have ht : t = 0 := (mul_eq_zero.mp (show t*((a*d-b*c)^2 - q*c^2*r) = 0 by
    linear_combination -(a*d-b*c)*h₅ - q*c*h₆)).resolve_right det
  have hu : u = 0 := (mul_eq_zero.mp (show u*((a*d-b*c)^2 - q*c^2*r) = 0 by
    linear_combination -(a*d-b*c)*h₆ - r*c*h₅)).resolve_right det
  simp only [hu,ht,zero_mul,add_zero,zero_add] at h₁ h₂
  exact ⟨hu,(mul_eq_zero.mp h₁).resolve_right hc,(mul_eq_zero.mp h₂).resolve_right hc,ht⟩

def Outside (x : V) : Prop := ¬ (P.dot i.B x = 0 ∧ P.dot i.C x = 0)


theorem mixed (j : Frame P) (bsq : IsSquare (P.dot i.B i.B))
    (cns : ¬ IsSquare (P.dot j.C j.C)) (hb : i.Outside j.B) (hc : j.Outside i.C)
    {x y z : V} (h : x+y+z = 0) (hi : i.Hit x y z) (hj : j.Hit z x y) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨hx,hy,hz⟩ := hi
  obtain ⟨hz',hx',hy'⟩ := hj
  obtain ⟨u,v,hu⟩ := i.unpack hx
  obtain ⟨s,t,hs⟩ := j.unpack hz'
  have eq : x+z = -y := eq_neg_of_add_eq_zero_left (by rw [show x+z+y = x+y+z by abel,h])
  have h₃ : P.dot i.B (x+z) = 0 := by rw [eq,P.neg,hy,neg_zero]
  have h₄ : P.dot j.C (x+z) = 0 := by rw [eq,P.neg,hy',neg_zero]
  rw [hu,P.add,P.scale,P.scale,P.sym j.B i.B,P.sym j.B i.C] at hx'
  rw [hs,P.add,P.scale,P.scale] at hz
  rw [hu,hs,P.add,P.add,P.add,P.scale,P.scale,P.scale,P.scale,i.perp,mul_zero,add_zero] at h₃
  rw [hu,hs,P.add,P.add,P.add,P.scale,P.scale,P.scale,P.scale,P.sym j.C j.B,
    j.perp,mul_zero,zero_add,P.sym j.C i.B,P.sym j.C i.C] at h₄
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gram i.bne bsq cns (fun he he' => hb ⟨he',he⟩)
    (fun he he' => hc ⟨(P.sym _ _).trans he,(P.sym _ _).trans he'⟩) hx' hz h₃ h₄
  simp only [zero_smul,add_zero] at hu hs
  exact ⟨hu,by simpa [hu,hs] using h,hs⟩

def Skew (j : Frame P) : Prop := ∀ x, i.heavy x = 0 → j.heavy x = 0 → x = 0


def DualSkew (j : Frame P) : Prop := ∀ x, P.dot i.B x = 0 → P.dot i.C x = 0 →
  P.dot j.B x = 0 → P.dot j.C x = 0 → x = 0

theorem aligned (j : Frame P) (sk : i.Skew j) (sk' : i.DualSkew j)
    {x y z : V} (h : x+y+z = 0) (hi : i.Hit x y z) (hj : j.Hit x y z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx := sk x hi.1 hj.1
  have hz : z = -y := eq_neg_of_add_eq_zero_left (by rw [add_comm]; simpa [hx] using h)
  have hy := sk' y hi.2.1 (by simpa [hz] using hi.2.2) hj.2.1 (by simpa [hz] using hj.2.2)
  exact ⟨hx,hy,by rw [hz,hy,neg_zero]⟩

def rotated (n : Fin 3) (x y z : V) : Prop :=
  match n with
  | 0 => i.Hit x y z
  | 1 => i.Hit z x y
  | 2 => i.Hit y z x

theorem collide (n : Fin 3) {x y u v : V} (he : i.op n x y = i.op n u v) :
    i.rotated n (x-u) (y-v) (-((x-u)+(y-v))) := by
  have ht : x+y-(u+v) = x-u+(y-v) := by abel
  fin_cases n <;> simp only [op] at he <;>
    simpa only [rotated,Hit,ht,Form.neg,heavy_neg,neg_eq_zero] using i.hit he



def Fit (j : Frame P) : Prop := IsSquare (P.dot i.B i.B) ∧ ¬IsSquare (P.dot j.C j.C) ∧
    i.Outside j.B ∧ j.Outside i.C

theorem aligned_pair [Finite V] (n : Fin 3) (j : Frame P) (sk : i.Skew j) (dk : i.DualSkew j) :
    Pair (i.op n) (j.op n) := by
  apply Function.Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  have hi := i.collide n (Prod.mk.inj he).1
  have hj := j.collide n (Prod.mk.inj he).2
  let X := x-u
  let Y := y-v
  let Z := -(X+Y)
  have h₁ : X+Y+Z = 0 := add_neg_cancel _
  have h₂ : Y+Z+X = 0 := by rw [add_comm _ X,← add_assoc,h₁]
  have h₃ : Z+X+Y = 0 := by rw [add_comm _ Y,← add_assoc,h₂]
  suffices X = 0 ∧ Y = 0 from Prod.ext (sub_eq_zero.mp this.1) (sub_eq_zero.mp this.2)
  fin_cases n
  · have w := i.aligned j sk dk h₁ hi hj
    exact ⟨w.1,w.2.1⟩
  · have w := i.aligned j sk dk h₃ hi hj
    exact ⟨w.2.1,w.2.2⟩
  · have w := i.aligned j sk dk h₂ hi hj
    exact ⟨w.2.2,w.1⟩

theorem mixed_pair [Finite V] (n : Fin 3) (j : Frame P) (fit : i.Fit j) :
    Pair (i.op n) (j.op (n+1)) := by
  obtain ⟨bsq,cns,hb,hc⟩ := fit
  apply Function.Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  have hi := i.collide n (Prod.mk.inj he).1
  have hj := j.collide (n+1) (Prod.mk.inj he).2
  let X := x-u
  let Y := y-v
  let Z := -(X+Y)
  have h₁ : X+Y+Z = 0 := add_neg_cancel _
  have h₂ : Y+Z+X = 0 := by rw [add_comm _ X,← add_assoc,h₁]
  have h₃ : Z+X+Y = 0 := by rw [add_comm _ Y,← add_assoc,h₂]
  suffices X = 0 ∧ Y = 0 from Prod.ext (sub_eq_zero.mp this.1) (sub_eq_zero.mp this.2)
  fin_cases n
  · have w := i.mixed j bsq cns hb hc h₁ hi hj
    exact ⟨w.1,w.2.1⟩
  · have w := i.mixed j bsq cns hb hc h₃ hi hj
    exact ⟨w.2.1,w.2.2⟩
  · have w := i.mixed j bsq cns hb hc h₂ hi hj
    exact ⟨w.2.2,w.1⟩

variable {I J K : Type*}

def Pack (g : I → Frame P) : Prop :=
  ∀ a b, a ≠ b → (g a).Skew (g b) ∧ (g a).DualSkew (g b)

theorem family [Finite V] (g : I → Frame P) (h : J → Frame P) (k : K → Frame P)
    (fg : Pack g) (fh : Pack h) (fk : Pack k)
    (gh : ∀ a b, (g a).Fit (h b)) (hk : ∀ a b, (h a).Fit (k b))
    (kg : ∀ a b, (k a).Fit (g b)) :
    ∃ f : I ⊕ J ⊕ K → Op V, Family f := by
  let f := Sum.elim (fun a => (g a).op 0)
    (Sum.elim (fun b => (h b).op 1) (fun c => (k c).op 2))
  refine ⟨f,?_,?_⟩
  · rintro (a|b|c)
    · exact assoc (g a) 0
    · exact assoc (h b) 1
    · exact assoc (k c) 2
  rintro (a|a|a) (b|b|b) hn
  · have t := fg a b (fun e => hn (by rw [e]))
    exact aligned_pair _ 0 _ t.1 t.2
  · exact mixed_pair _ 0 _ (gh a b)
  · exact (mixed_pair _ 2 _ (kg b a)).symm
  · exact (mixed_pair _ 0 _ (gh b a)).symm
  · have t := fh a b (fun e => hn (by rw [e]))
    exact aligned_pair _ 1 _ t.1 t.2
  · exact mixed_pair _ 1 _ (hk a b)
  · exact mixed_pair _ 2 _ (kg a b)
  · exact (mixed_pair _ 1 _ (hk b a)).symm
  · have t := fk a b (fun e => hn (by rw [e]))
    exact aligned_pair _ 2 _ t.1 t.2

end Frame

end
end Orth.Polar

