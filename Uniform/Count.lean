import Select
import Mathlib.Tactic.Linarith

/-! Count the norm circles, the exceptional halves and the surviving labels. -/
namespace Orth.Radii
open Finset QuadraticAlgebra
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {d : F} [hd : Fact (¬ IsSquare d)]

def parameter (d : F) : Option F → E d
  | none => 1
  | some t => star (⟨t,1⟩ : E d) / (⟨t,1⟩ : E d)

omit [Fintype F] in
theorem parametrize {a : E d} (ha : norm a = 1) : ∃ t, parameter d t = a := by
  obtain ⟨x,hx,h⟩ := phase ha
  by_cases hi : x.im = 0
  · have he : star x = x := by ext <;> simp [hi]
    exact ⟨none,mul_right_cancel₀ hx ((one_mul x).trans (he.symm.trans h))⟩
  let z := (⟨x.re / x.im,1⟩ : E d)
  have hz : z ≠ 0 := fun he => one_ne_zero (congrArg im he : (1 : F) = 0)
  have hf : x.im • z = x := by
    ext <;> simp [z]
    rw [mul_comm,div_mul_cancel₀ _ hi]
  refine ⟨some (x.re/x.im),(div_eq_iff hz).mpr ?_⟩
  change star z = a * z
  apply smul_right_injective (E d) hi
  dsimp only
  rw [← show star (x.im • z) = x.im • star z from flip_smul true z x.im,← mul_smul_comm,hf,h]

theorem circle (r : F) (hr : r ≠ 0) [DecidableEq F] :
    #(univ.filter fun u : E d => norm u = r) ≤ Fintype.card F + 1 := by
  classical
  let S := univ.filter fun u : E d => norm u = r
  by_cases he : S.Nonempty
  · obtain ⟨v,hv⟩ := he
    have hv' : norm v = r := (mem_filter.mp hv).2
    have hn : v ≠ 0 := by intro h; rw [h,norm_zero] at hv'; exact hr hv'.symm
    let g (t : Option F) := parameter d t * v
    have hs : S ⊆ univ.image g := by
      intro u hu
      have hm : norm (u / v) = 1 := by
        apply mul_right_cancel₀ (nz hn)
        rw [← map_mul,div_mul_cancel₀ _ hn,one_mul,hv']
        exact (mem_filter.mp hu).2
      obtain ⟨t,ht⟩ := parametrize hm
      exact mem_image.mpr ⟨t,mem_univ _,by rw [show g t = parameter d t * v from rfl,ht,
        div_mul_cancel₀ _ hn]⟩
    exact (card_le_card hs).trans (card_image_le.trans (by rw [card_univ,Fintype.card_option]))
  · have h : S = ∅ := not_nonempty_iff_eq_empty.mp he
    change #S ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _

def forbidden (r : F) (f : Bool) := r ≠ 0 ∧ r ≠ 1 ∧ (f = true ∨ r ≠ -1)

theorem count (a : E d) (h2 : (2:F) ≠ 0) (f : Bool) :
    Fintype.card F ^ 2 + (if f then 3 else 4) ≤ Nat.card (Label a f) +
      (if f then 3 else 4) * Fintype.card F := by
  classical
  let A := univ.filter fun u : E d => norm u = 1
  let B := univ.filter fun u : E d => norm u = -1
  let H := if f then (∅ : Finset (E d)) else B
  let R := univ.filter fun r : F => forbidden r f
  let U := R.image (representative d)
  let W := R.image fun r => a*representative d r
  let S := univ.filter fun u : E d => Good a u ∧ (f = true ∨ norm u ≠ -1)
  have ha : #A ≤ Fintype.card F + 1 := circle 1 one_ne_zero
  have hb : #B ≤ Fintype.card F + 1 := circle (-1) (neg_ne_zero.mpr one_ne_zero)
  have hh : #H ≤ (if f then 0 else Fintype.card F + 1) := by
    unfold H
    split
    · exact le_of_eq card_empty
    · exact hb
  have hr : #R + (if f then 2 else 3) = Fintype.card F := by
    let Z : Finset F := if f then {0,1} else {0,1,-1}
    have hne : (1 : F) ≠ -1 := by
      intro h
      apply h2
      rw [← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]
      exact h
    have hc : #Z = (if f then 2 else 3) := by unfold Z; split <;> simp [hne]
    have eq : R = univ \ Z := by
      ext r
      unfold R Z
      split <;> rename_i hf <;> simp [forbidden,hf,not_or]
    rw [eq,← hc,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have hs : (univ : Finset (E d)) ⊆ S ∪ (A ∪ (H ∪ (U ∪ W))) := by
    intro u _
    simp only [mem_union]
    by_cases h : norm u = 1
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))
    by_cases ht : f = true ∨ norm u ≠ -1
    · by_cases hu : u ∈ U ∨ u ∈ W
      · exact Or.inr (Or.inr (Or.inr hu))
      refine Or.inl (mem_filter.mpr ⟨mem_univ _,⟨h,fun hz => ?_⟩,ht⟩)
      have hR : norm u ∈ R := mem_filter.mpr ⟨mem_univ _,hz,h,ht⟩
      exact ⟨fun he => hu (Or.inl (mem_image.mpr ⟨_,hR,he.symm⟩)),
        fun he => hu (Or.inr (mem_image.mpr ⟨_,hR,he.symm⟩))⟩
    · obtain ⟨h₁,h₂⟩ := not_or.mp ht
      refine Or.inr (Or.inr (Or.inl ?_))
      unfold H
      rw [ite_eq_right h₁]
      exact mem_filter.mpr ⟨mem_univ _,not_not.mp h₂⟩
  have hsc := card_le_card hs
  rw [card_univ,size] at hsc
  have h₁ := card_union_le S (A ∪ (H ∪ (U ∪ W)))
  have h₂ := card_union_le A (H ∪ (U ∪ W))
  have h₃ := card_union_le H (U ∪ W)
  have h₄ := card_union_le U W
  have h₅ : #U ≤ #R := card_image_le
  have h₆ : #W ≤ #R := card_image_le
  have he : Nat.card (Label a f) = #S := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [he]
  by_cases hf : f = true
  · rw [ite_eq_left hf] at hh hr ⊢
    omega
  · rw [ite_eq_right hf] at hh hr ⊢
    omega

end
end Orth.Radii

