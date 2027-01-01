import Radii

/-! Explicit choice of directions on reciprocal circles. -/
namespace Orth.Radii
open Polar QuadraticAlgebra
noncomputable section

variable {F : Type*} [Field F] {d : F} [hd : Fact (¬ IsSquare d)]

omit hd in
/-- Elementary Hilbert 90 in a quadratic extension. -/
theorem phase {a : E d} (ha : norm a = 1) : ∃ x : E d, x ≠ 0 ∧ star x = a*x := by
  by_cases h : 1 + star a = 0
  · have h' := congrArg star h
    rw [star_add,star_one,star_star,star_zero] at h'
    have hh := eq_neg_of_add_eq_zero_left (by rw [add_comm,h'] : a + 1 = 0)
    exact ⟨w d,w_ne,by rw [w_star,hh,neg_one_mul]⟩
  have hh : a * star a = 1 := by rw [← algebraMap_norm_eq_mul_star,ha,map_one]
  exact ⟨1+star a,h,by rw [star_add,star_one,star_star,mul_add,mul_one,hh,add_comm]⟩

def representative (d : F) (r : F) : E d := by
  classical
  exact if h : ∃ u : E d, norm u = r then h.choose else 0

omit [Fact (¬IsSquare d)] in
theorem rep_spec (u : E d) : norm (representative d (norm u)) = norm u := by
  classical
  unfold representative
  split
  · next h => exact h.choose_spec
  · next h => exact (h ⟨u,rfl⟩).elim

theorem directions (u : E d) :
    ∃ x : E d, x ≠ 0 ∧ (norm u ≠ 0 →
      star x = (star (representative d (norm u)⁻¹)*u)*x) := by
  by_cases h : norm u = 0
  · exact ⟨1,one_ne_zero,fun he => (he h).elim⟩
  have hr : norm (representative d (norm u)⁻¹) = (norm u)⁻¹ := by
    have hi : norm u⁻¹ = (norm u)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,inv_mul_cancel₀ (by intro he; simp [he] at h),norm_one]
    rw [← hi,rep_spec]
  obtain ⟨x,hx,he⟩ := phase (a := star (representative d (norm u)⁻¹)*u)
    (by rw [map_mul,norm_star,hr,inv_mul_cancel₀ h])
  exact ⟨x,hx,fun _ => he⟩

variable [Fintype F]

def key {A : Type*} [Fintype A] (x : A) := Fintype.equivFin A x

def kind (r : F) : Bool := decide (key r < key r⁻¹)

def Ordinary (r : F) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

def Good (a u : E d) : Prop :=
  norm u ≠ 1 ∧ (norm u ≠ 0 → u ≠ representative d (norm u) ∧ u ≠ a * representative d (norm u))

abbrev Label (a : E d) (full : Bool) := {u : E d // Good a u ∧ (full = true ∨ norm u ≠ -1)}

def Open (a u x : E d) : Prop := norm u ≠ 0 →
  star x = (star (representative d (norm u)⁻¹)*u)*x ∨
  star x = (star (a * representative d (norm u)⁻¹)*u)*x

omit [Fact (¬IsSquare d)] in
theorem kind_ne {r s : F} (ho : Ordinary r) (he : s*r = 1) : kind r ≠ kind s := by
  have hs : s = r⁻¹ := eq_inv_of_mul_eq_one_left he
  have h : r ≠ r⁻¹ := by
    intro h'
    have hh : r^2 = 1 := by rw [pow_two,show r*r = s*r from congrArg (· * r) (h'.trans hs.symm),he]
    exact (sq_eq_one_iff.mp hh).elim ho.2.1 ho.2.2
  have h' : key r ≠ key r⁻¹ := (Fintype.equivFin F).injective.ne h
  rw [hs]
  unfold kind
  rw [inv_inv]
  rcases lt_or_gt_of_ne h' with h''|h'' <;> simp [h'',not_lt_of_ge h''.le]


omit [Fintype F] in
theorem exclude {a u v x : E d} (hv : Good a v) (hx : x ≠ 0) (hs : Open a u x)
    {b c : Bool} (ho : norm v * norm u = 1 → c ≠ b) :
    flip c (flip b x) ≠ star v * (u*x) := by
  intro h
  have h' := congrArg norm h
  rw [flip_norm,flip_norm,map_mul,norm_star,map_mul,← mul_assoc] at h'
  have e : norm v * norm u = 1 := mul_right_cancel₀ (nz hx) (h'.symm.trans (one_mul _).symm)
  have hu0 : norm u ≠ 0 := fun he => by simp [he] at e
  have hv0 : norm v ≠ 0 := fun he => by simp [he] at e
  have hun : u ≠ 0 := fun he => hu0 (by rw [he,norm_zero])
  rw [flip_other (ho e),← mul_assoc] at h
  have heq : norm v = (norm u)⁻¹ := eq_inv_of_mul_eq_one_left e
  obtain ⟨hn,hp⟩ := hv.2 hv0
  rw [heq] at hn hp
  rcases hs hu0 with h₁|h₁
  · exact hn (star_injective (mul_right_cancel₀ hun (mul_right_cancel₀ hx (h.symm.trans h₁))))
  · exact hp (star_injective (mul_right_cancel₀ hun (mul_right_cancel₀ hx (h.symm.trans h₁))))

structure PlaneFrame (a : E d) (b : Bool) (u : E d) where
  frame : Frame (form d)
  witness : ∃ x, x ≠ 0 ∧ Realizes frame b u x

variable {a : E d} {full : Bool}

omit [Fintype F] in
theorem pack (g : F → Bool) (l : ∀ i : Label a full, PlaneFrame a (g (norm i.val)) i.val) :
    Frame.Pack (fun i => (l i).frame) := by
  intro i j hij
  obtain ⟨x,hx,hi⟩ := (l i).witness
  obtain ⟨y,hy,hj⟩ := (l j).witness
  have h : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  exact ⟨skew hi hj (congrArg g) h,dual hi hj hx hy (congrArg g) h⟩

def Visible (a : E d) (b : Bool) (u : E d) (z : V d) : Prop :=
  ∃ x, x ≠ 0 ∧ Open a u x ∧ z = graph b u x

omit [Fintype F] in
theorem outside {u v : E d} {b c : Bool} (l : PlaneFrame a c v)
    (hv : Good a v) {z : V d} (hz : Visible a b u z)
    (ho : norm v * norm u = 1 → c ≠ b) : l.frame.Outside z := by
  by_contra hn
  obtain ⟨x,hx,h₁,rfl⟩ := hz
  obtain ⟨y,hy,h₂⟩ := l.witness
  exact exclude hv hx h₁ ho (on_polar h₂ hy hn)


def Strong {u : E d} {b : Bool} (l : PlaneFrame a b u) : Prop :=
  IsSquare ((form d).dot l.frame.B l.frame.B) ∧ ¬IsSquare ((form d).dot l.frame.C l.frame.C) ∧
  Visible a b u l.frame.B ∧ Visible a b u l.frame.C

theorem both (hm : IsSquare (-1 : F)) (g : F → Bool) (f : Bool) :
    ∃ l : ∀ i : Label (-1 : E d) f, PlaneFrame (-1 : E d) (g (norm i.val)) i.val,
      ∀ i, Strong (l i) := by
  let I := Label (-1 : E d) f
  choose x hx he using fun u : I => directions u.val
  choose j hj hk hl using fun u : I => realize hm u.property.1.1 (hx u) (g (norm u.val))
  refine ⟨fun u => ⟨j u, x u,hx u,hj u⟩,fun u => ⟨hk u,hl u,?_⟩⟩
  have h₁ : Open (-1 : E d) u.val (x u) := fun h => Or.inl (he u h)
  have h₂ : Open (-1 : E d) u.val (w d*x u) := by
    intro h
    right
    rw [star_mul,w_star,he u h,neg_one_mul,star_neg]
    ring
  rcases hj u with ⟨hb,hc⟩|⟨hc,hb⟩
  · exact ⟨⟨_,hx u,h₁,hb⟩,⟨_,mul_ne_zero w_ne (hx u),h₂,hc⟩⟩
  · exact ⟨⟨_,mul_ne_zero w_ne (hx u),h₂,hb⟩,⟨_,hx u,h₁,hc⟩⟩

omit [Fintype F] in
theorem fit {u v : E d} {b c : Bool} {l : PlaneFrame a b u} {m : PlaneFrame a c v}
    (hu : Good a u) (hv : Good a v) (hl : Strong l) (hm : Strong m)
    (ho : norm u * norm v = 1 → b ≠ c) : l.frame.Fit m.frame :=
  ⟨hl.1,hm.2.1,outside l hu hm.2.2.1 ho,
    outside m hv hl.2.2.2 (fun he => Ne.symm (ho ((mul_comm _ _).trans he)))⟩

def switching (x : Bool) (r : F) : Bool := if key r = key (-1 : F) then x else kind r

theorem opposing {s r : F} {x y : Bool} (h : s*r = 1) (hs : s ≠ 1)
    (hp : s = -1 → r = -1 → x ≠ y) : switching x s ≠ switching y r := by
  have h₁ : s = -1 ↔ r = -1 := by
    constructor
    · intro he
      rw [he,neg_one_mul] at h
      exact neg_eq_iff_eq_neg.mp h
    · intro he
      rw [he,mul_neg_one] at h
      exact neg_eq_iff_eq_neg.mp h
  by_cases t : s = -1
  · simpa [switching,t,h₁.mp t] using hp t (h₁.mp t)
  have h' : s ≠ 0 := fun he => by simp [he] at h
  have h₂ : key s ≠ key (-1 : F) := (Fintype.equivFin F).injective.ne t
  have h₃ : key r ≠ key (-1 : F) := (Fintype.equivFin F).injective.ne (mt h₁.mpr t)
  simpa only [switching,h₂,h₃,ite_false] using kind_ne ⟨h',hs,t⟩ ((mul_comm _ _).trans h)

theorem build (hm : IsSquare (-1 : F)) :
    ∃ f : Label (-1 : E d) true ⊕ Label (-1 : E d) true ⊕ Label (-1 : E d) false →
      Op (V d), Family f := by
  obtain ⟨g,hg⟩ := both (d := d) hm (switching false) true
  obtain ⟨h,hh⟩ := both (d := d) hm (switching true) true
  obtain ⟨k,hk⟩ := both (d := d) hm (switching false) false
  refine Frame.family _ _ _ (pack _ g) (pack _ h) (pack _ k) ?_ ?_ ?_
  · exact fun u v => fit u.property.1 v.property.1 (hg u) (hh v)
      (fun he => opposing he u.property.1.1 (fun _ _ => by decide))
  · exact fun u v => fit u.property.1 v.property.1 (hh u) (hk v)
      (fun he => opposing he u.property.1.1 (fun _ _ => by decide))
  · exact fun u v => fit u.property.1 v.property.1 (hk u) (hg v)
      (fun he => opposing he u.property.1.1 (fun hx _ => ((u.property.2.resolve_left
        (by decide)) hx).elim))

end
end Orth.Radii

