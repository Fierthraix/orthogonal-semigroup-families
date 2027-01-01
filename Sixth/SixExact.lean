import SixLower
import SixBounds

/-! Exact maximum at p⁶ for all primes. -/
namespace Orth.Six
open OrthCost

variable {p : ℕ} {X : Type*} [Fintype X]

/-- Problem 15.7 at n=p⁶. Families are actual sets of binary operations. -/
theorem problem15_7_sixth (hp : Nat.Prime p) (hn : Fintype.card X = p^6) :
    IsGreatest {m : ℕ | ∃ S : Set (X → X → X),
      (∀ f ∈ S, ∀ x y z, f (f x y) z = f x (f y z)) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Function.Bijective (fun u : X × X => (f u.1 u.2,g u.1 u.2))) ∧
      S.ncard = m} (p^4+p^2+1) := by
  classical
  constructor
  · obtain ⟨f,hf⟩ := lower hp hn
    let _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [hn]; exact one_lt_pow₀ hp.one_lt (by decide))
    have hi : Function.Injective f := by
      intro i j he
      by_contra hne
      obtain ⟨x,y,hxy⟩ := exists_pair_ne X
      obtain ⟨v,hv⟩ := (hf.2 i j hne).2 (x,y)
      obtain ⟨ha,hb⟩ := Prod.mk.inj hv
      rw [he] at ha
      exact hxy (ha.symm.trans hb)
    refine ⟨Set.range f,?_,?_,by rw [Set.ncard_range_of_injective hi,Nat.card_fin]⟩
    · rintro _ ⟨i,rfl⟩
      exact hf.1 i
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
      exact hf.2 i j (fun h => hne (congrArg f h))
  · rintro m ⟨S,hf,hg,rfl⟩
    have h : Family (fun f : S => f.val) :=
      ⟨fun f => hf _ f.property,fun f g hne => hg _ f.property _ g.property
        (fun he => hne (Subtype.ext he))⟩
    exact (Nat.card_eq_fintype_card (α := ↥S)).le.trans (upper hp hn h)

end Orth.Six

