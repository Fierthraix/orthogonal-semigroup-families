import Profile625
import Profile2401

/-! Problem 15.7 phrased with sets of operations and explicit paired outputs. -/
namespace Orth
variable {X : Type*} [Fintype X]

def allowed (S : Set (X → X → X)) : Prop :=
  (∀ f ∈ S, ∀ x y z, f (f x y) z = f x (f y z)) ∧
  ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
    Function.Bijective (fun v : X × X => (f v.1 v.2, g v.1 v.2))

theorem sizes [Nontrivial X] :
    {m : ℕ | ∃ S : Set (X → X → X), allowed S ∧ S.ncard = m} =
    {m : ℕ | ∃ f : Fin m → Op X, Family f} := by
  classical
  ext m
  constructor
  · rintro ⟨S,h,rfl⟩
    let e : Fin S.ncard ≃ S :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card]; rfl)
    exact ⟨fun i => (e i).val,fun i => h.1 _ (e i).property,
      fun i j ne => h.2 _ (e i).property _ (e j).property
        (fun he => ne (e.injective (Subtype.ext he)))⟩
  · rintro ⟨f,h⟩
    refine ⟨Set.range f,⟨?_,?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact h.1 i
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact h.2 i j (fun ij => ne (congrArg f ij))
    rw [Set.ncard_range_of_injective (distinct h),Nat.card_fin]

theorem problem15_7_625 (hn : Fintype.card X = 625) :
    IsGreatest {m : ℕ | ∃ S : Set (X → X → X), allowed S ∧ S.ncard = m} 57 := by
  let _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [sizes]
  exact order625_maximum hn

theorem problem15_7_2401 (hn : Fintype.card X = 2401) :
    IsGreatest {m : ℕ | ∃ S : Set (X → X → X), allowed S ∧ S.ncard = m} 120 := by
  let _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [sizes]
  exact order2401_maximum hn

end Orth

