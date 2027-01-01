import Two
import OrthFourth

/-! Problem 15.7 of Araújo et al. Uniform lower and upper bounds on actual
sets of operations. Both constructions work over arbitrary odd finite fields. Only the upper bound requires primality. -/

namespace Orth
open scoped Radii

variable {X : Type*} [Fintype X]

def allowable (S : Set (X → X → X)) : Prop :=
  (∀ f ∈ S, ∀ x y z, f (f x y) z = f x (f y z)) ∧
    ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      Function.Bijective (fun v : X × X => (f v.1 v.2, g v.1 v.2))

private theorem export_family {F : Type*} [Field F] [Fintype F] {d : F} {I : Type*} [Finite I]
    {q : ℕ} (hq : Fintype.card F = q) (hn : Fintype.card X = q^4)
    {f : I → Op (Radii.V d)} (hf : Family f) :
    ∃ S : Set (X → X → X), allowable S ∧ S.ncard = Nat.card I := by
  classical
  have hv : Fintype.card X = Fintype.card (Radii.V d) := by
    rw [hn,Fintype.card_prod,Radii.size,hq]
    ring
  obtain ⟨g,hg⟩ := transport (Equiv.refl _) (Fintype.equivOfCardEq hv) hf
  have hq2 : 1 < q := hq ▸ Fintype.one_lt_card
  let _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [hn]; exact one_lt_pow₀ hq2 (by decide))
  refine ⟨Set.range g,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hg.1 i
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact hg.2 i j (fun ij => ne (congrArg g ij))
  exact Set.ncard_range_of_injective (distinct hg)

theorem uniform_field (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) (hchar : ringChar F ≠ 2) (hmod : q % 4 = 1)
    (hn : Fintype.card X = q^4) :
    ∃ S : Set (X → X → X), allowable S ∧ 3*q^2 + 10 ≤ S.ncard + 10*q := by
  classical
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare hchar
  let _ : Fact (¬ IsSquare d) := ⟨hd⟩
  have h₂ : (2:F) ≠ 0 := Ring.two_ne_zero hchar
  have hs := Radii.count (-1 : Radii.E d) h₂ true
  have hs' := Radii.count (-1 : Radii.E d) h₂ false
  have hm : IsSquare (-1:F) := FiniteField.isSquare_neg_one_iff.mpr (by rw [hq,hmod]; decide)
  obtain ⟨f,hf⟩ := Radii.build (d := d) hm
  obtain ⟨S,hS,e⟩ := export_family hq hn hf
  refine ⟨S,hS,?_⟩
  rw [e,Nat.card_sum,Nat.card_sum]
  simp only [hq,ite_true,Bool.false_eq_true,ite_false] at hs hs'
  omega

open Polynomial in
theorem uniform_two (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) (hchar : ringChar F ≠ 2) (hmod : q % 4 = 3)
    (hn : Fintype.card X = q^4) :
    ∃ S : Set (X → X → X), allowable S ∧ 2*q^2 + 6 ≤ S.ncard + 6*q := by
  classical
  have hm : ¬IsSquare (-1:F) := fun he => (FiniteField.isSquare_neg_one_iff.mp he)
    (hq ▸ hmod)
  let _ : Fact (¬IsSquare (-1:F)) := ⟨hm⟩
  obtain ⟨a,b,he⟩ := FiniteField.exists_root_sum_quadratic (degree_X_pow 2)
    (degree_X_pow_sub_C two_pos (-1:F)) (by omega)
  have he' : a^2 + b^2 = -1 := by
    simp at he
    exact eq_neg_of_add_eq_zero_left (by rw [add_assoc,he])
  let t : Radii.E (-1:F) := ⟨a,b⟩
  have ht : ¬IsSquare (QuadraticAlgebra.norm t) := by
    rw [show QuadraticAlgebra.norm t = -1 by
      simp [QuadraticAlgebra.norm_def,t,← pow_two,he']]
    exact hm
  obtain ⟨f,hf⟩ := Radii.two rfl ht
  obtain ⟨S,hS,e⟩ := export_family hq hn hf
  refine ⟨S,hS,?_⟩
  have hs := Radii.count (t / star t) (Ring.two_ne_zero hchar) true
  rw [e,Nat.card_sum,Nat.card_sum,show Nat.card Empty = 0 by simp]
  simp only [hq,ite_true] at hs
  omega

theorem uniform_upper {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^4)
    (S : Set (X → X → X)) (ha : allowable S) : S.ncard + 6*p ≤ 3*p^2 + 18 := by
  classical
  have hf : Family (fun i : S => i.val) :=
    ⟨fun i => ha.1 _ i.property,fun i j ne => ha.2 _ i.property _ j.property
      (fun h => ne (Subtype.ext h))⟩
  have h := fourth_upper hp hn hf
  have hcard : S.ncard = Fintype.card S := Nat.card_eq_fintype_card
  rw [hcard]
  by_contra! hbad
  have hbig : p^2 + 7 ≤ (Fintype.card S+2)/3 + 2*p := by omega
  have ht := Nat.mul_le_mul_left p hbig
  linarith only [h,hbad,ht]

theorem problem15_7_uniform {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 1)
    (hn : Fintype.card X = p^4) :
    (∃ S : Set (X → X → X), allowable S ∧ 3*p^2 + 10 ≤ S.ncard + 10*p) ∧
    (∀ S : Set (X → X → X), allowable S → S.ncard + 6*p ≤ 3*p^2 + 18) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨uniform_field (ZMod p) (ZMod.card p) (by rw [ZMod.ringChar_zmod_n]; omega) hmod hn,
    uniform_upper hp hn⟩

theorem problem15_7_two {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 3)
    (hn : Fintype.card X = p^4) :
    (∃ S : Set (X → X → X), allowable S ∧ 2*p^2 + 6 ≤ S.ncard + 6*p) ∧
    (∀ S : Set (X → X → X), allowable S → S.ncard + 6*p ≤ 3*p^2 + 18) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨uniform_two (ZMod p) (ZMod.card p) (by rw [ZMod.ringChar_zmod_n]; omega) hmod hn,
    uniform_upper hp hn⟩

end Orth

