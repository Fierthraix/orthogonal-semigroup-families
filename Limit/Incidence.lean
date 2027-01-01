import Rays
import FillPairs

/-! Each candidate has at most one conflicting label on either side.
Distinct candidates at the same label have separate conflicts. -/
namespace Orth.Asy
open Matrix Module

variable {F : Type} [Field F] [NeZero (2 : F)] (g : Data F)
variable {k : ℕ} {x y : M F} {i : Fin 3}

theorem noNext (hx : IsUnit x) (hy : y ≠ 0) (h : D (g.K i) x ≤ T g (i+1) y) : False := by
  exact crosses g i hx hy (fun _ hu => (T_reverse _ _ _ _).mp (h hu))

theorem noPrev (hx : x ≠ 0) (hy : IsUnit y) (h : D (g.K (i+1)) x ≤ T g i y) : False :=
  crosses g i hy hx (fun u hu _ hv => (T_iff _ _ _ _).mp (h hv) u hu)

theorem certain (j : Fin 3) {a b : Idx F} (hx : x ≠ 0)
    (ha : x ∈ T g j (base a)) (hb : x ∈ T g j (base b)) : a = b := by
  by_contra h
  exact hx (Submodule.disjoint_def.mp (T_skew g j h) x ha hb)

def shift (K : M F) (U : Submodule F (M F)) : Submodule F (M F) where
  carrier := {x | K*x ∈ U}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change K*(x+y) ∈ U
    rw [mul_add]
    exact U.add_mem hx hy
  smul_mem' := fun a x hx => by
    change K*(a • x) ∈ U
    rw [Matrix.mul_smul]
    exact U.smul_mem _ hx

omit [NeZero (2 : F)] in
theorem transported {z : M F} (hz : z ≠ 0) (h : D (g.K i) z ≤ shift (g.K i) (T g (i+1) y)) :
    D (g.K i) z ≤ T g (i+1) y := by
  have hn : g.K i*z ≠ 0 := fun he => hz ((g.unitK i).mul_left_cancel
    (he.trans (mul_zero _).symm))
  rw [← D_eq (g.disc i) (K_mem _ z) hn]
  rintro t ⟨a,b,rfl⟩
  exact (T g (i+1) y).add_mem ((T g (i+1) y).smul_mem _ (show g.K i*z ∈ T g (i+1) y
    from h (memD _ _))) ((T g (i+1) y).smul_mem _ (show g.K i*(g.K i*z) ∈ T g (i+1) y
    from h (K_mem _ _)))

abbrev Label (F : Type) [Field F] := Fin 3 × Idx F

def Options (g : Data F) (k : ℕ) := ∀ a : Label F, Choice (g.K a.1) (base a.2) k

def Direct (o : Options g k) (a : Label F) (s : Fin k) (j : Idx F) :=
  (o a).point s ∈ T g (a.1+2) (base j)

def Reverse (o : Options g k) (a : Label F) (s : Fin k) (j : Idx F) :=
  g.K a.1 * (o a).point s ∈ T g (a.1+1) (base j)

theorem direct_inj (o : Options g k) (a : Label F)
    (s t : Fin k) (j : Idx F) (hs : Direct g o a s j) (ht : Direct g o a t j) : s = t := by
  by_contra he
  have bad := (o a).span he (T g (a.1+2) (base j)) hs ht
  have h : (a.1+2)+1 = a.1 := (show ∀ i : Fin 3, i+2+1=i by decide) _
  exact noPrev g (i := a.1+2) (base_unit a.2).ne_zero (base_unit j) (by rw [h]; exact bad)

theorem reverse_inj (o : Options g k) (a : Label F)
    (s t : Fin k) (j : Idx F) (hs : Reverse g o a s j) (ht : Reverse g o a t j) : s = t := by
  by_contra he
  exact noNext g (i := a.1) (base_unit a.2) (base_unit j).ne_zero
    (transported g (base_unit a.2).ne_zero ((o a).span he
      (shift (g.K a.1) (T g (a.1+1) (base j))) hs ht))


variable [Fintype F]

omit [NeZero (2 : F)] in
theorem makeOptions (hk : 2*k = Fintype.card F + 1) : Nonempty (Options g k) :=
  ⟨fun a => Classical.choice (choices (g.disc a.1) (g.sign a.1) (base_unit a.2) hk)⟩

def Clear (o : Options g k) (S : Finset (Label F)) (f : Label F → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, b.1 = a.1 + 1 →
    ¬Direct g o b (f b) a.2 ∧ ¬Reverse g o a (f a) b.2

omit [NeZero (2 : F)] in
theorem idx_card : Nat.card (Idx F) = Fintype.card F * (Fintype.card F - 1) := by
  rw [Nat.card_prod,Nat.card_units,Nat.card_eq_fintype_card]

theorem many (o : Options g k) (hk : 2*k = Fintype.card F + 1) (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (Label F), ∃ f : Label F → Fin k, Clear g o S f ∧
      Nat.card (Label F) * m * k ≤ S.card * m * k + Nat.card (Label F)*(k+m^3) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (Idx F) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card (α := Idx F),idx_card]
    exact (show k ≤ Fintype.card F by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  choose l hl hl' using fun a => fill hcard (Direct g o a)
    (fun t _ _ => certain g _ ((o a).unit t).ne_zero) (direct_inj g o a)
  choose r hr hr' using fun a => fill hcard (Reverse g o a)
    (fun t _ _ => certain g _ ((g.unitK _).mul ((o a).unit t)).ne_zero) (reverse_inj g o a)
  let L (a : Label F) (t : Fin k) : Label F := (a.1+2,l a t)
  let R' (a : Label F) (t : Fin k) : Label F := (a.1+1,r a t)
  obtain ⟨S,f,hS,hs⟩ := select (k := k) (by omega) (Fintype.card_fin k) L R'
    (fun a _ _ he => hl a (Prod.mk.inj he).2)
    (fun a _ _ he => hr a (Prod.mk.inj he).2)
    (fun a _ _ he => (show ∀ i : Fin 3, i+2 ≠ i+1 by decide) a.1 (Prod.mk.inj he).1) m hm
  refine ⟨S,f,?_,by simpa only [Nat.card_eq_fintype_card] using hs⟩
  intro a ha b hb he
  constructor
  · intro h
    have e : L b (f b) = a := Prod.ext (show b.1+2 = a.1 by
      rw [he]; exact (show ∀ i : Fin 3, i+1+2=i by decide) _) (hl' b _ _ h)
    exact (hS b hb).1 (e.symm ▸ ha)
  · intro h
    have e : R' a (f a) = b := Prod.ext he.symm (hr' a _ _ h)
    exact (hS a ha).2 (e.symm ▸ hb)

end Orth.Asy

