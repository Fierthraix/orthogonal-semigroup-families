import Polar
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! A partial spread and the equations of its orthogonal complements. -/
namespace Orth.Radii
open Polar QuadraticAlgebra
noncomputable section

variable {F : Type*} [Field F] {d : F}

abbrev E (d : F) := QuadraticAlgebra F d 0
abbrev V (d : F) := E d × E d

scoped instance [Fintype F] : Fintype (E d) :=
  Fintype.ofEquiv _ (equivProd d 0).symm

theorem size [Fintype F] : Fintype.card (E d) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (equivProd d 0),Fintype.card_prod,pow_two]

def form (d : F) : Form F (V d) where
  dot x y := (star x.1 * y.1).re - (star x.2 * y.2).re
  sym x y := by simp [re_mul]; ring
  add x y z := by simp only [Prod.fst_add,Prod.snd_add,mul_add,re_add]; ring
  scale x y a := by simp only [Prod.smul_fst,Prod.smul_snd,mul_smul_comm,re_smul,smul_eq_mul]; ring

def flip (b : Bool) (x : E d) := if b then star x else x

@[simp] theorem twice (b : Bool) (x : E d) : flip b (flip b x) = x := by cases b <;> simp [flip]
@[simp] theorem flip_norm (b : Bool) (x : E d) : norm (flip b x) = norm x := by
  cases b <;> simp [flip]
@[simp] theorem flip_zero (b : Bool) : flip b (0 : E d) = 0 := by cases b <;> simp [flip]

theorem flip_other {b c : Bool} (h : b ≠ c) (x : E d) :
    flip b (flip c x) = star x := by cases b <;> cases c <;> simp_all [flip]

theorem flip_smul (b : Bool) (x : E d) (a : F) : flip b (a • x) = a • flip b x := by
  cases b
  · rfl
  · change star (a • x) = a • star x
    ext <;> simp

theorem flip_add (b : Bool) (x y : E d) : flip b (x+y) = flip b x + flip b y := by
  cases b <;> simp [flip]

def graph (b : Bool) (u x : E d) : V d := (flip b x,u*x)

theorem graph_add (b : Bool) (u x y : E d) (a e : F) :
    a • graph b u x + e • graph b u y = graph b u (a • x + e • y) := by
  simp only [graph,flip_add,flip_smul,mul_add,mul_smul_comm]
  rfl

theorem dot_graph (b : Bool) (u x : E d) (y : V d) :
    (form d).dot (graph b u x) y = (star x * (flip b y.1 - star u * y.2)).re := by
  change (star (flip b x)*y.1).re - (star (u*x)*y.2).re = _
  rw [star_mul,mul_sub,re_sub,mul_assoc]
  cases b <;> simp [flip]

theorem self_dot (b : Bool) (u x : E d) :
    (form d).dot (graph b u x) (graph b u x) = (1 - norm u) * norm x := by
  have H (z : E d) : (star z*z).re = norm z := by simp [norm_def]; ring
  change (star (flip b x)*flip b x).re - (star (u*x)*(u*x)).re = _
  rw [H,H,flip_norm,map_mul,sub_mul,one_mul]

def w (d : F) : E d := ⟨0,1⟩

@[simp] theorem w_norm : norm (w d) = -d := by simp [w,norm_def]
@[simp] theorem w_star : star (w d) = -w d := by ext <;> simp [w]
theorem w_ne : w d ≠ 0 := fun he => one_ne_zero (congrArg im he : (1 : F) = 0)

theorem cross_dot (b : Bool) (u x : E d) :
    (form d).dot (graph b u x) (graph b u (w d * x)) = 0 := by
  rw [dot_graph]
  change (star x * (flip b (flip b (w d*x)) - star u * (u*(w d*x)))).re = 0
  rw [twice,show star x * (w d*x - star u * (u*(w d*x))) =
    w d * (x * star x - (u*x) * star (u*x)) by rw [star_mul]; ring,
    ← algebraMap_norm_eq_mul_star,← algebraMap_norm_eq_mul_star,← map_sub]
  simp [w]

variable [hd : Fact (¬ IsSquare d)]

theorem d_ne : d ≠ 0 := fun h => hd.out (h.symm ▸ IsSquare.zero)

theorem nz {x : E d} (h : x ≠ 0) : norm x ≠ 0 := by
  intro he
  have hv := algebraMap_norm_eq_mul_star x
  rw [he,map_zero] at hv
  exact mul_ne_zero h (star_ne_zero.mpr h) hv.symm

theorem polar {x : E d} (hx : x ≠ 0) {b : Bool} {u : E d} {y : V d}
    (h : (form d).dot (graph b u x) y = 0)
    (h' : (form d).dot (graph b u (w d*x)) y = 0) :
    flip b y.1 = star u * y.2 := by
  rw [dot_graph] at h h'
  rw [star_mul,mul_comm (star x),mul_assoc,w_star] at h'
  let z := star x * (flip b y.1 - star u*y.2)
  have hi : z.im = 0 := by
    change (-w d * z).re = 0 at h'
    simpa [w,d_ne] using h'
  have hz : z = 0 := QuadraticAlgebra.ext h hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (star_ne_zero.mpr hx))


/-- A chosen basis determines exactly the graph plane and its polar. -/
def Realizes (i : Frame (form d)) (b : Bool) (u x : E d) : Prop :=
  (i.B = graph b u x ∧ i.C = graph b u (w d*x)) ∨
  (i.C = graph b u x ∧ i.B = graph b u (w d*x))

variable {i j : Frame (form d)} {b c : Bool} {u v x y : E d}

omit [Fact (¬IsSquare d)] in
theorem on_graph (hi : Realizes i b u x) {z : V d} (hz : i.heavy z = 0) :
    z.2 = u * flip b z.1 := by
  obtain ⟨a,k,h⟩ := i.unpack hz
  rcases hi with ⟨hb,hc⟩ | ⟨hc,hb⟩
  · rw [h,hb,hc,graph_add]
    simp only [graph,twice]
  · rw [h,hb,hc,graph_add]
    simp only [graph,twice]

theorem on_polar (hi : Realizes i b u x) (hx : x ≠ 0) {z : V d} (h : ¬ i.Outside z) :
    flip b z.1 = star u * z.2 := by
  obtain ⟨h₁,h₂⟩ := not_not.mp h
  rcases hi with ⟨hb,hc⟩ | ⟨hc,hb⟩ <;> rw [hb] at h₁ <;> rw [hc] at h₂
  · exact polar hx h₁ h₂
  · exact polar hx h₂ h₁

theorem skew (hi : Realizes i b u x) (hj : Realizes j c v y)
    (hc : norm u = norm v → b = c) (hne : u ≠ v) : i.Skew j := by
  intro z h₁ h₂
  have a := on_graph hi h₁
  have a' := on_graph hj h₂
  by_cases h : z.1 = 0
  · exact Prod.ext h (by rw [a,h,flip_zero,mul_zero]; rfl)
  have e := a.symm.trans a'
  have he := congrArg norm e
  rw [map_mul,map_mul,flip_norm,flip_norm] at he
  rw [hc (mul_right_cancel₀ (nz h) he)] at e
  exact (hne (mul_right_cancel₀ (fun he => h (by rw [← twice c z.1,he,flip_zero])) e)).elim

theorem dual (hi : Realizes i b u x) (hj : Realizes j c v y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : norm u = norm v → b = c) (hne : u ≠ v) :
    i.DualSkew j := by
  intro z h₁ h₂ h₃ h₄
  have a := on_polar hi hx (not_not.mpr ⟨h₁,h₂⟩)
  have a' := on_polar hj hy (not_not.mpr ⟨h₃,h₄⟩)
  by_cases h : z.2 = 0
  · exact Prod.ext (by rw [← twice b z.1,a,h,mul_zero,flip_zero]; rfl) h
  have ha := congrArg norm a
  have ha' := congrArg norm a'
  rw [flip_norm,map_mul,norm_star] at ha ha'
  rw [hc (mul_right_cancel₀ (nz h) (ha.symm.trans ha'))] at a
  exact (hne (star_injective (mul_right_cancel₀ h (a.symm.trans a')))).elim

variable [Fintype F]

theorem realize (hm : IsSquare (-1 : F)) (hu : norm u ≠ 1) (hx : x ≠ 0) (b : Bool) :
    ∃ i : Frame (form d), Realizes i b u x ∧
      IsSquare ((form d).dot i.B i.B) ∧ ¬IsSquare ((form d).dot i.C i.C) := by
  classical
  let B := graph b u x
  let C := graph b u (w d*x)
  have hB : (form d).dot B B ≠ 0 := by
    unfold B
    rw [self_dot]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (nz hx)
  have hC : (form d).dot C C = -d * (form d).dot B B := by
    unfold B C
    rw [self_dot,self_dot,map_mul,w_norm]
    ring
  have hns : ¬ IsSquare (-d) := fun hh => hd.out (by simpa using hm.mul hh)
  have hk : (form d).dot C C ≠ 0 := hC.symm ▸ mul_ne_zero (neg_ne_zero.mpr d_ne) hB
  have hc : quadraticChar F ((form d).dot C C) = - quadraticChar F ((form d).dot B B) := by
    rw [hC,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hns,neg_one_mul]
  by_cases hh : IsSquare ((form d).dot B B)
  · refine ⟨⟨B,C,cross_dot _ _ _,hB,hk⟩,
      Or.inl ⟨rfl,rfl⟩,hh,quadraticChar_neg_one_iff_not_isSquare.mp ?_⟩
    rw [hc,(quadraticChar_one_iff_isSquare hB).mpr hh]
  · refine ⟨⟨C,B,((form d).sym _ _).trans (cross_dot _ _ _),hk,hB⟩,
      Or.inr ⟨rfl,rfl⟩,(quadraticChar_one_iff_isSquare hk).mp ?_,hh⟩
    rw [hc,quadraticChar_neg_one_iff_not_isSquare.mpr hh,neg_neg]

end
end Orth.Radii

