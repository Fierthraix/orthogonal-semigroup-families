import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
Orthogonal semigroup operations on the square of a finite field.
Araújo et al., Problem 15.7.
-/
namespace Orth
open Function

abbrev Op (X : Type*) := X → X → X

def Pair {X : Type*} (f g : Op X) : Prop :=
  Bijective (fun v : X × X => (f v.1 v.2, g v.1 v.2))

theorem Pair.symm {X : Type*} {f g : Op X} (h : Pair f g) : Pair g f :=
  (Equiv.prodComm X X).bijective.comp h

def Family {A X : Type*} (f : A → Op X) : Prop :=
  (∀ a x y z, f a (f a x y) z = f a x (f a y z)) ∧
  ∀ a b, a ≠ b → Pair (f a) (f b)

abbrev Plane (K : Type*) := K × K
abbrev Dir (K : Type*) := Option K

variable {K : Type*} [Field K]

def proj : Dir K → Plane K → K
  | none, x => x.2
  | some a, x => x.1 + a*x.2

theorem linear (a : Dir K) (x y : Plane K) : proj a (x+y) = proj a x + proj a y := by
  cases a <;> simp [proj,mul_add,add_assoc,add_left_comm]

theorem separate {a b : Dir K} (h : a ≠ b) {x y : Plane K}
    (ha : proj a x = proj a y) (hb : proj b x = proj b y) : x = y := by
  obtain ⟨x,t⟩ := x
  obtain ⟨y,u⟩ := y
  cases a <;> cases b <;> simp [proj] at ha hb h
  · subst u
    simp_all
  · subst u
    simp_all
  · rename_i a b
    have he : (a-b)*t = (a-b)*u := by
      rw [sub_mul,sub_mul]
      have q := congrArg₂ (· - ·) ha hb
      simpa only [add_sub_add_left_eq_sub] using q
    have ht : t = u := mul_left_cancel₀ (sub_ne_zero.mpr h) he
    subst u
    simp_all

variable [Finite K]

noncomputable def basis (a b : Dir K) (h : a ≠ b) : Plane K ≃ K × K :=
  Equiv.ofBijective (fun v => (proj a v,proj b v))
    (Injective.bijective_of_finite (fun _ _ e => separate h (congrArg Prod.fst e) (congrArg Prod.snd e)))

noncomputable def left (a b : Dir K) (h : a ≠ b) : Op (Plane K) :=
  fun x y => (basis a b h).symm (proj a x,proj b (x+y))

noncomputable def right (a b : Dir K) (h : a ≠ b) : Op (Plane K) :=
  fun x y => (basis a b h).symm (proj a y,proj b (x+y))

noncomputable def band (a b : Dir K) (h : a ≠ b) : Op (Plane K) :=
  fun x y => (basis a b h).symm (proj a x,proj b y)

variable {a b c d : Dir K} (h : a ≠ b) (k : c ≠ d)

@[simp] theorem left₁ (x y) : proj a (left a b h x y) = proj a x :=
  congrArg Prod.fst ((basis a b h).apply_symm_apply _)
@[simp] theorem left₂ (x y) : proj b (left a b h x y) = proj b (x+y) :=
  congrArg Prod.snd ((basis a b h).apply_symm_apply _)
@[simp] theorem right₁ (x y) : proj a (right a b h x y) = proj a y :=
  congrArg Prod.fst ((basis a b h).apply_symm_apply _)
@[simp] theorem right₂ (x y) : proj b (right a b h x y) = proj b (x+y) :=
  congrArg Prod.snd ((basis a b h).apply_symm_apply _)
@[simp] theorem band₁ (x y) : proj a (band a b h x y) = proj a x :=
  congrArg Prod.fst ((basis a b h).apply_symm_apply _)
@[simp] theorem band₂ (x y) : proj b (band a b h x y) = proj b y :=
  congrArg Prod.snd ((basis a b h).apply_symm_apply _)

theorem assoc_left (x y z) :
    left a b h (left a b h x y) z = left a b h x (left a b h y z) := by
  apply separate h <;> simp [linear,add_assoc]

theorem assoc_right (x y z) :
    right a b h (right a b h x y) z = right a b h x (right a b h y z) := by
  apply separate h <;> simp [linear,add_assoc]

theorem assoc_band (x y z) :
    band a b h (band a b h x y) z = band a b h x (band a b h y z) := by
  apply separate h <;> simp

theorem left_left (ha : a ≠ c) (hb : b ≠ d) :
    Pair (left a b h) (left c d k) := by
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have ea := congrArg (proj a) e1
  have eb := congrArg (proj b) e1
  have ec := congrArg (proj c) e2
  have ed := congrArg (proj d) e2
  simp only [left₁,left₂] at ea eb ec ed
  have hx := separate ha ea ec
  have hp := separate hb eb ed
  subst u
  exact Prod.ext rfl (add_left_cancel hp)

theorem right_right (ha : a ≠ c) (hb : b ≠ d) :
    Pair (right a b h) (right c d k) := by
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have ea := congrArg (proj a) e1
  have eb := congrArg (proj b) e1
  have ec := congrArg (proj c) e2
  have ed := congrArg (proj d) e2
  simp only [right₁,right₂] at ea eb ec ed
  have hy := separate ha ea ec
  have hp := separate hb eb ed
  subst v
  exact Prod.ext (add_right_cancel hp) rfl

theorem band_band (ha : a ≠ c) (hb : b ≠ d) :
    Pair (band a b h) (band c d k) := by
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have ea := congrArg (proj a) e1
  have eb := congrArg (proj b) e1
  have ec := congrArg (proj c) e2
  have ed := congrArg (proj d) e2
  simp only [band₁,band₂] at ea eb ec ed
  exact Prod.ext (separate ha ea ec) (separate hb eb ed)

theorem left_right (ha : a ≠ c) (hb : b ≠ d) :
    Pair (left a b h) (right c d k) := by
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have ea := congrArg (proj a) e1
  have eb := congrArg (proj b) e1
  have ec := congrArg (proj c) e2
  have ed := congrArg (proj d) e2
  simp only [left₁,left₂,right₁,right₂] at ea eb ec ed
  have hp := separate hb eb ed
  have e' := congrArg (proj c) hp
  simp only [linear,ec,add_left_inj] at e'
  have hx := separate ha ea e'
  subst u
  exact Prod.ext rfl (add_left_cancel hp)

theorem left_band (ha : a ≠ c) (hb : b ≠ d) :
    Pair (left a b h) (band c d k) := by
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have ea := congrArg (proj a) e1
  have eb := congrArg (proj b) e1
  have ec := congrArg (proj c) e2
  have ed := congrArg (proj d) e2
  simp only [left₁,left₂,band₁,band₂] at ea eb ec ed
  have hx := separate ha ea ec
  subst u
  simp only [linear,add_right_inj] at eb
  exact Prod.ext rfl (separate hb eb ed)

theorem right_band (ha : a ≠ d) (hb : b ≠ c) :
    Pair (right a b h) (band c d k) := by
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have ea := congrArg (proj a) e1
  have eb := congrArg (proj b) e1
  have ec := congrArg (proj c) e2
  have ed := congrArg (proj d) e2
  simp only [right₁,right₂,band₁,band₂] at ea eb ec ed
  have hy := separate ha ea ed
  subst v
  simp only [linear,add_left_inj] at eb
  exact Prod.ext (separate hb eb ec) rfl

theorem construct {T U : Type*} (l r : T → Dir K) (u v : U → Dir K)
    (hl : Injective l) (hr : Injective r) (hu : Injective u) (hv : Injective v)
    (lr : ∀ i j, l i ≠ r j) (uv : ∀ j, u j ≠ v j)
    (lu : ∀ i j, l i ≠ u j) (rv : ∀ i j, r i ≠ v j) :
    ∃ f : T ⊕ T ⊕ U → Op (Plane K), Family f := by
  let f : T ⊕ T ⊕ U → Op (Plane K) :=
    Sum.elim (fun i => left (l i) (r i) (lr i i))
      (Sum.elim (fun i => right (r i) (l i) (lr i i).symm)
        (fun i => band (u i) (v i) (uv i)))
  refine ⟨f,?_,?_⟩
  · rintro (i | i | i)
    · exact assoc_left (lr i i)
    · exact assoc_right (lr i i).symm
    · exact assoc_band (uv i)
  · rintro (i | i | i) (j | j | j) hij
    · have e : i ≠ j := by rintro rfl; exact hij rfl
      exact left_left _ _ (hl.ne e) (hr.ne e)
    · exact left_right _ _ (lr i j) (lr j i).symm
    · exact left_band _ _ (lu i j) (rv i j)
    · exact (left_right _ _ (lr j i) (lr i j).symm).symm
    · have e : i ≠ j := by rintro rfl; exact hij rfl
      exact right_right _ _ (hr.ne e) (hl.ne e)
    · exact right_band _ _ (rv i j) (lu i j)
    · exact (left_band _ _ (lu j i) (rv j i)).symm
    · exact (right_band _ _ (rv j i) (lu j i)).symm
    · have e : i ≠ j := by rintro rfl; exact hij rfl
      exact band_band _ _ (hu.ne e) (hv.ne e)

theorem transport {A B X Y : Type*} (i : B ≃ A) (j : Y ≃ X)
    {f : A → Op X} (h : Family f) :
    ∃ g : B → Op Y, Family g := by
  refine ⟨fun s x y => j.symm (f (i s) (j x) (j y)),?_,?_⟩
  · intro s x y z
    simp only [Equiv.apply_symm_apply,h.1]
  · intro a b hn
    exact (Equiv.prodCongr j.symm j.symm).bijective.comp
      ((h.2 _ _ (i.injective.ne hn)).comp (Equiv.prodCongr j j).bijective)

theorem anySize {p n : ℕ} [Fact p.Prime] {A X : Type*} [Fintype X] [Fintype A]
    (hn : Fintype.card X = p^2) (ha : Fintype.card A = n)
    {f : A → Op (Plane (ZMod p))} (h : Family f) :
    ∃ g : Fin n → Op X, Family g := by
  exact transport ((Fintype.equivOfCardEq (ha.trans (Fintype.card_fin n).symm)).symm)
    (Fintype.equivOfCardEq (show Fintype.card X = Fintype.card (Plane (ZMod p)) by
      rw [hn,Fintype.card_prod,ZMod.card,pow_two])) h

theorem lower {p : ℕ} (hp : Nat.Prime p) {X : Type*} [Fintype X] (hn : Fintype.card X = p^2) :
    ∃ f : Fin (3*(p+1)/2) → Op X, Family f := by
  rcases hp.eq_two_or_odd with he | ho
  · subst p
    let _ : Fact (Nat.Prime 2) := ⟨hp⟩
    let e : Fin 3 ≃ Dir (ZMod 2) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_option,ZMod.card])
    let u : Fin 2 → Fin 3 := fun x => x.succ
    let v : Fin 2 → Fin 3 := fun x => if x = 0 then 2 else 0
    have hu : Injective u := by unfold Injective u; decide
    have hv : Injective v := by unfold Injective v; decide
    have huv : ∀ j, u j ≠ v j := by unfold u v; decide
    have h0 : ∀ j, (0 : Fin 3) ≠ u j := by unfold u; decide
    have h1 : ∀ j, (1 : Fin 3) ≠ v j := by unfold v; decide
    obtain ⟨f,hf⟩ := construct (fun _ : Fin 1 => e 0) (fun _ : Fin 1 => e 1)
      (e ∘ u) (e ∘ v) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      (e.injective.comp hu) (e.injective.comp hv)
      (fun _ _ => e.injective.ne (by decide)) (fun j => e.injective.ne (huv j))
      (fun _ j => e.injective.ne (h0 j)) (fun _ j => e.injective.ne (h1 j))
    exact anySize hn (by simp) hf
  · let _ : Fact (Nat.Prime p) := ⟨hp⟩
    let k := (p+1)/2
    let e : Fin k ⊕ Fin k ≃ Dir (ZMod p) := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_option,ZMod.card]
      unfold k
      omega)
    let l (i : Fin k) := e (Sum.inl i)
    let r (i : Fin k) := e (Sum.inr i)
    have hl : Injective l := e.injective.comp Sum.inl_injective
    have hr : Injective r := e.injective.comp Sum.inr_injective
    have he (i j) : l i ≠ r j := e.injective.ne (by simp)
    obtain ⟨f,hf⟩ := construct l r r l hl hr hr hl he
      (fun i => (he i i).symm) he (fun i j => (he j i).symm)
    exact anySize hn (by simp only [Fintype.card_sum,Fintype.card_fin]; unfold k; omega) hf

end Orth
