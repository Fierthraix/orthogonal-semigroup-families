import OrthCube
import Mathlib.FieldTheory.Finite.Extension

/-! A cubic coordinate construction over every finite field, including square order. -/

namespace Orth.Six
open Cubic FiniteField Module

theorem lower_field {X : Type*} [Fintype X] (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {q : ℕ} (hF : Nat.card F = q)
    (hn : Fintype.card X = q^3) :
    ∃ f : Fin (q^2+q+1) → Op X, Family f := by
  let E := Extension F p 3
  have hd : finrank F E = 3 := finrank_extension F p 3
  have he : Nat.card E = Nat.card F ^ 3 := natCard_extension F p 3
  obtain ⟨b,w,b0,b1,b2⟩ := generator hd
  obtain ⟨f,hf⟩ := cubic_family b0 b1 b2 he hd
  have hl : Nat.card (Label F E) = q^2+q+1 := by rw [labels hd,hF]
  let _ : Finite (Label F E) := (Nat.card_pos_iff.mp (by rw [hl]; omega)).2
  let i := (Finite.equivFinOfCardEq hl).symm
  let j := (Finite.equivFinOfCardEq (show Nat.card X = q^3 by
    rw [Nat.card_eq_fintype_card,hn])).trans (Finite.equivFinOfCardEq (he.trans
      (congrArg (· ^ 3) hF))).symm
  exact Orth.transport i j hf

theorem lower {X : Type*} [Fintype X] {p : ℕ} (hp : Nat.Prime p)
    (hn : Fintype.card X = p^6) :
    ∃ f : Fin (p^4+p^2+1) → Op X, Family f := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [show p^4=(p^2)^2 by ring]
  exact lower_field (GaloisField p 2) p (GaloisField.card p 2 (by decide))
    (by rw [hn]; ring)

end Orth.Six

