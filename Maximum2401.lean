import Inverses2401

/-! Lifting the certificates to a maximum on arbitrary sets of order 2401. -/
namespace Orth.Seven
open Matrix Function

theorem entry_eq (a b : ℕ) (r c : I) :
    (entry a b r c : K) = (unpack a * unpack b) r c := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [entry,Nat.cast_add,Nat.cast_mul,unpack,Matrix.of_apply]

theorem identities (i : Label) :
    P i * P i = P i ∧ Q i * Q i = Q i ∧ P i * Q i = Q i * P i := by
  have lift {a b : ℕ} (h : a % 7 = b) : (a : K) = (b : K) := by
    rw [← h,ZMod.natCast_mod]
  have lift' {a b : ℕ} (h : a % 7 = b % 7) : (a : K) = (b : K) :=
    (lift h).trans (ZMod.natCast_mod _ _)
  refine ⟨Matrix.ext fun r c => ?_,Matrix.ext fun r c => ?_,Matrix.ext fun r c => ?_⟩
  · have h := lift (projection i r c).1
    rw [entry_eq] at h
    exact h
  · have h := lift (projection i r c).2.1
    rw [entry_eq] at h
    exact h
  · have h := lift' (projection i r c).2.2
    rw [entry_eq,entry_eq] at h
    exact h

def B (i j : Label) (k : ℕ) := unpack (block i j k)

theorem lift_entry (i j : Label) (k : ℕ) (w : Label → ℕ) (r c : I) :
    (combined i j k w r c : K) =
    (B i j k * unpack (w i) + B i j (k+1) * unpack (w j)) r c := by
  rw [combined,ZMod.natCast_mod,Nat.cast_add,entry_eq,entry_eq,Matrix.add_apply]
  rfl

theorem blocks (i j : Label) (small : i.val < 6) (h : i < j) :
    B i j 0 * P i + B i j 1 * P j = 1 ∧
    B i j 0 * Q i + B i j 1 * Q j = 0 ∧
    B i j 2 * P i + B i j 3 * P j = 0 ∧
    B i j 2 * Q i + B i j 3 * Q j = 1 := by
  have t := checked i j small h
  unfold P Q
  refine ⟨Matrix.ext fun r c => ?_,Matrix.ext fun r c => ?_,
    Matrix.ext fun r c => ?_,Matrix.ext fun r c => ?_⟩
  · rw [← lift_entry i j 0 wordP,(t r c).1,Matrix.one_apply]
    split <;> simp
  · rw [← lift_entry i j 0 wordQ,(t r c).2.1,Matrix.zero_apply,Nat.cast_zero]
  · rw [← lift_entry i j 2 wordP,(t r c).2.2.1,Matrix.zero_apply,Nat.cast_zero]
  · rw [← lift_entry i j 2 wordQ,(t r c).2.2.2,Matrix.one_apply]
    split <;> simp

def law (i : Label) (x y : V) : V := P i *ᵥ x + Q i *ᵥ y

theorem assoc (i x y z) : law i (law i x y) z = law i x (law i y z) := by
  obtain ⟨p,q,s⟩ := identities i
  simp only [law,mulVec_add,mulVec_mulVec,p,q,s,add_assoc]

theorem decode (i j : Label) (a b : M) (x y : V) :
    a *ᵥ law i x y + b *ᵥ law j x y =
    (a * P i + b * P j) *ᵥ x + (a * Q i + b * Q j) *ᵥ y := by
  simp only [law,mulVec_add,mulVec_mulVec,add_mulVec]
  exact add_add_add_comm _ _ _ _

theorem initial (i j : Label) (small : i.val < 6) (h : i < j) : Pair (law i) (law j) := by
  obtain ⟨a,b,c,d⟩ := blocks i j small h
  apply Injective.bijective_of_finite
  have l : LeftInverse (fun v : V × V =>
      (B i j 0 *ᵥ v.1 + B i j 1 *ᵥ v.2,
       B i j 2 *ᵥ v.1 + B i j 3 *ᵥ v.2))
      (fun v : V × V => (law i v.1 v.2, law j v.1 v.2)) := by
    rintro ⟨x,y⟩
    simp only [decode,a,b,c,d,one_mulVec,zero_mulVec,add_zero,zero_add]
  exact l.injective


def R : M := unpack wordR

theorem R_inj : Injective (fun x : V => R *ᵥ x) := by
  have eq : unpack wordS * R = 1 := by
    ext r c
    have h := congrArg (fun a : ℕ => (a : K)) (invertible r c)
    change ((entry wordS wordR r c % 7 : ℕ) : K) = ((if r = c then 1 else 0 : ℕ) : K) at h
    rw [ZMod.natCast_mod,entry_eq] at h
    rw [Matrix.one_apply]
    unfold R
    rw [h]
    split <;> simp
  have l : LeftInverse (fun y => unpack wordS *ᵥ y) (fun x : V => R *ᵥ x) := by
    intro x
    exact (mulVec_mulVec x (unpack wordS) R).trans (by rw [eq,one_mulVec])
  exact l.injective

theorem transform (i : Label) (hi : 6 ≤ i.val) (x y : V) :
    R *ᵥ law i x y = law (prev i) (R *ᵥ x) (R *ᵥ y) := by
  have lift {a b : ℕ} (h : a % 7 = b % 7) : (a : K) = (b : K) := by
    rw [← ZMod.natCast_mod a 7,h,ZMod.natCast_mod]
  have ip : R * P i = P (prev i) * R := by
    ext r c
    have e := lift (intertwine i hi r c).1
    rw [entry_eq,entry_eq] at e
    exact e
  have iq : R * Q i = Q (prev i) * R := by
    ext r c
    have e := lift (intertwine i hi r c).2
    rw [entry_eq,entry_eq] at e
    exact e
  simp only [law,mulVec_add,mulVec_mulVec,ip,iq]

theorem pair (i j : Label) (h : i < j) : Pair (law i) (law j) := by
  by_cases small : i.val < 6
  · exact initial i j small h
  have hij : i.val < j.val := h
  have hi : 6 ≤ i.val := by omega
  have hj : 6 ≤ j.val := by omega
  have down := pair (prev i) (prev j) (by change i.val-6 < j.val-6; omega)
  apply Injective.bijective_of_finite
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  have e : law i x y = law i a b := (Prod.mk.inj eq).1
  have f : law j x y = law j a b := (Prod.mk.inj eq).2
  have t : (R *ᵥ x,R *ᵥ y) = (R *ᵥ a,R *ᵥ b) :=
    down.1 (Prod.ext
      (show law (prev i) (R *ᵥ x) (R *ᵥ y) = law (prev i) (R *ᵥ a) (R *ᵥ b) by
        rw [← transform i hi,← transform i hi,e])
      (show law (prev j) (R *ᵥ x) (R *ᵥ y) = law (prev j) (R *ᵥ a) (R *ᵥ b) by
        rw [← transform j hj,← transform j hj,f]))
  exact Prod.ext (R_inj (Prod.mk.inj t).1) (R_inj (Prod.mk.inj t).2)
termination_by i.val
decreasing_by unfold prev; simp; omega

theorem one_twenty : Family law := by
  refine ⟨assoc,fun i j h => ?_⟩
  rcases lt_or_gt_of_ne h with lt|gt
  · exact pair i j lt
  · exact (pair j i gt).symm

theorem lower {X : Type*} [Fintype X] (hn : Fintype.card X = 2401) :
    ∃ f : Fin 120 → Op X, Family f := by
  have hc : Fintype.card X = Fintype.card V := by
    rw [hn,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    rfl
  exact transport (Equiv.refl _) (Fintype.equivOfCardEq hc) one_twenty

end Orth.Seven

namespace Orth

theorem order2401_maximum {X : Type*} [Fintype X] (hn : Fintype.card X = 2401) :
    IsGreatest {n : ℕ | ∃ f : Fin n → Op X, Family f} 120 := by
  refine ⟨Seven.lower hn,?_⟩
  rintro n ⟨f,hf⟩
  have t := fourth_upper (by decide : Nat.Prime 7) hn hf
  rw [Fintype.card_fin] at t
  omega

end Orth



