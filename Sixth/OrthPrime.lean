import OrthUpper
import OrthCost

/-! Sharp maximum for prime orders in Problem 15.7. -/

namespace OrthCost

theorem prime_cost {X : Type*} [Fintype X] {p : ℕ} (hp : Nat.Prime p) (hn : Nat.card X = p)
    {f : X → X → X} (ha : Assoc f) (hb : Balanced f) (e : X) :
    p+2 ≤ Nat.card {x // f x e = f e e} + Nat.card {x // f e x = f e e} +
      Nat.card {x // f x e = f e x} := by
  change p+2 ≤ Nat.card (Fiber (rev f) e) + Nat.card (Fiber f e) + Nat.card (CenterAt f e)
  have h := (factor ha hb e).trans hn
  have k := (factor ha.rev_op hb.rev_op e).trans hn
  have hpos : 0 < Nat.card (CenterAt f e) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  have h1 := hp.pos
  rcases (Nat.dvd_prime hp).mp ⟨_,h.symm⟩ with h' | h' <;>
    rcases (Nat.dvd_prime hp).mp ⟨_,k.symm⟩ with k' | k'
  · rw [h',one_mul] at h
    rw [k',one_mul] at k
    have hc := center_bound ha hb e hp (.inl h) (k.trans hn.symm)
    omega
  all_goals omega

end OrthCost

namespace Orth

open Function

variable {X A : Type*} [Fintype X] [Fintype A]

theorem prime_upper {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p)
    {f : A → Op X} (h : Family f) : Fintype.card A ≤ 3 := by
  by_contra! bad
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by rw [hn]; exact hp.pos)
  have hs := sum_bound h e (fun i => OrthCost.prime_cost hp
    (by rw [Nat.card_eq_fintype_card,hn]) (h.1 i) (balanced h (by omega) i) e)
  rw [hn] at hs
  have gt := Nat.mul_lt_mul_of_pos_left bad (show 0 < p-1 by have := hp.two_le; omega)
  have hp1 : p-1+1=p := by have := hp.two_le; omega
  nlinarith [congrArg (· * Fintype.card A) hp1]

private theorem three_ops (Y : Type*) [Finite Y] [AddGroup Y] :
    ∃ g : Unit ⊕ Unit ⊕ Unit → Op Y, Family g := by
  let a : Op Y := fun x _ => x
  let b : Op Y := fun _ y => y
  let c : Op Y := (· + ·)
  have ab : Pair a b := bijective_id
  have ac : Pair a c := by
    apply Injective.bijective_of_finite
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨he,hf⟩ := Prod.mk.inj h
    change x = u at he
    subst u
    exact Prod.ext rfl (add_left_cancel hf)
  have bc : Pair b c := by
    apply Injective.bijective_of_finite
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨he,hf⟩ := Prod.mk.inj h
    change y = v at he
    subst v
    exact Prod.ext (add_right_cancel hf) rfl
  refine ⟨Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (fun _ => c)),?_,?_⟩
  · rintro (_ | _ | _) x y z
    · rfl
    · rfl
    · exact add_assoc x y z
  · rintro (_ | _ | _) (_ | _ | _) h
    · exact (h rfl).elim
    · exact ab
    · exact ac
    · exact ab.symm
    · exact (h rfl).elim
    · exact bc
    · exact ac.symm
    · exact bc.symm
    · exact (h rfl).elim

/-- Both projections and cyclic addition work for every positive order. -/
theorem three_lower (hn : 0 < Fintype.card X) : ∃ f : Fin 3 → Op X, Family f := by
  let _ : NeZero (Fintype.card X) := ⟨hn.ne'⟩
  obtain ⟨_,h⟩ := three_ops (ZMod (Fintype.card X))
  exact transport (Fintype.equivOfCardEq (by simp))
    (Fintype.equivOfCardEq (by rw [ZMod.card])) h

theorem prime_maximum {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p) :
    IsGreatest {n : ℕ | ∃ f : Fin n → Op X, Family f} 3 := by
  refine ⟨three_lower (by rw [hn]; exact hp.pos),?_⟩
  rintro n ⟨f,hf⟩
  simpa only [Fintype.card_fin] using prime_upper hp hn hf

end Orth
