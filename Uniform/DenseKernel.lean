import OrthFourth
import OrthRect

/-! Rigidity of an individual large kernel in a family with slack. -/

namespace Orth.Dense
open Finset OrthCost

variable {A X : Type*} [Fintype A] [Fintype X] {f : A → Op X}
  {k q D : ℕ}

private theorem union_bound (h : Family f) (hb : ∀ i, Balanced (f i)) (y : X) :
    (∑ i, Nat.card {x // ∃ s, f i x s = f i y s}) + 1 ≤
      Fintype.card X + Fintype.card A := by
  classical
  let C (i : A) (x : X) := ∃ s, f i x s = f i y s
  have ub (x : X) : #(univ.filter (fun i => C i x)) + (if y = x then 1 else 0) ≤
      1 + (if y = x then Fintype.card A else 0) := by
    by_cases hx : y = x
    · simp only [hx,ite_true,add_comm 1]
      exact Nat.add_le_add_right (card_filter_le _ _) _
    simp only [hx,ite_false,add_zero]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨s,hs⟩ := (mem_filter.mp hi).2
    obtain ⟨t,ht⟩ := (mem_filter.mp hj).2
    exact same_row h hb (Ne.symm hx) s t hs ht
  have tot := sum_le_sum (s := univ) (fun x _ => ub x)
  rw [sum_add_distrib,sum_add_distrib] at tot
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,smul_eq_mul,mul_one,card_filter] at tot
  rw [sum_comm] at tot
  simpa only [C,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] using tot

omit [Fintype A] in
private theorem block_size (h : Family f) (hb : ∀ i, Balanced (f i)) (e y t : X) (i : A) :
    Nat.card {x // f i x t = f i y t} = Nat.card (Fiber (rev (f i)) e) := by
  have ha := (Assoc.rev_op (h.1 i))
  have hv := (hb i).rev_op
  exact (le_antisymm (fiber_move ha hv t y t) (fiber_move ha hv t t y)).trans
    (Profile.fiber_constant ha hv t e)

omit [Fintype A] in
private theorem transversal (h : Family f) (hb : ∀ i, Balanced (f i))
    (e s y z : X) (hk : 0 < k) (hn : Nat.card X = k*k) {i j : A} (hij : i ≠ j)
    (hi : Nat.card (Fiber (rev (f i)) e) = k)
    (hj : Nat.card (Fiber (rev (f j)) e) = k) :
    ∃ x : X, f i x s = f i y s ∧ f j x e = f j z e := by
  let B := {x // f i x s = f i y s}
  let φ : B → Row (rev (f j)) e := fun x => ⟨f j x.val e, x.val,rfl⟩
  have hφ : Function.Bijective φ := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x w hx
      apply Subtype.ext
      by_contra hne
      exact hij (same_row h hb hne s e (x.property.trans w.property.symm)
        (congrArg Subtype.val hx))
    · unfold B
      rw [block_size h hb e,hi]
      apply Nat.eq_of_mul_eq_mul_left hk
      exact hn.symm.trans (by simpa only [hj] using
        (factor (Assoc.rev_op (h.1 j)) (hb j).rev_op e).symm)
  obtain ⟨x,hx⟩ := hφ.2 ⟨f j z e,z,rfl⟩
  exact ⟨x.val,x.property,congrArg Subtype.val hx⟩

/-- A large kernel of size k on k² points is independent of the
right input as soon as strictly more than D other such kernels exist,
where D bounds the number of unused partners per point. -/
theorem large_kernel (h : Family f) (hb : ∀ i, Balanced (f i))
    (e : X) (hk : 0 < k) (hn : Nat.card X = k*k)
    (count : q ≤ Nat.card {i // Nat.card (Fiber (rev (f i)) e) = k})
    (budget : Fintype.card X + Fintype.card A ≤
      (∑ i, Nat.card (Fiber (rev (f i)) e)) + 1 + D)
    (gap : D + 1 < q) {i : A} (hi : Nat.card (Fiber (rev (f i)) e) = k) :
    ∀ z y s t, f i z s = f i y s → f i z t = f i y t := by
  classical
  intro z y s t hz
  by_contra hzt
  let S := univ.filter fun j => Nat.card (Fiber (rev (f j)) e) = k
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  have qS : q ≤ #S := by
    simpa only [S,Nat.card_eq_fintype_card,Fintype.card_subtype] using count
  let T := S.erase i
  have ht (j : T) : j.val ≠ i ∧ Nat.card (Fiber (rev (f j.val)) e) = k :=
    ⟨(mem_erase.mp j.property).1,(mem_filter.mp (mem_erase.mp j.property).2).2⟩
  choose x hx hxe using fun j : T => transversal h hb e t y z hk hn
    (Ne.symm (ht j).1) hi (ht j).2
  have hxz (j : T) : x j ≠ z := by
    intro he
    exact hzt (he ▸ hx j)
  have hxs (j : T) : f i (x j) s ≠ f i y s := fun he =>
    (ht j).1 (same_row h hb (hxz j) e s (hxe j) (he.trans hz.symm))
  have inj : Function.Injective x := by
    intro j l he
    apply Subtype.ext
    exact same_row h hb (hxz j) e e (hxe j) (by rw [he,hxe])
  let U (j : A) := {v // ∃ u, f j v u = f j y u}
  have extra : Nat.card (Fiber (rev (f i)) e) + #T ≤ Nat.card (U i) := by
    let B := {v // f i v s = f i y s}
    let ψ : B ⊕ T → U i := Sum.elim (fun v => ⟨v.val,s,v.property⟩) (fun j => ⟨x j,t,hx j⟩)
    have hψ : Function.Injective ψ := by
      rintro (v|j) (w|l) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : U i => a.val) he))
      · have hv : v.val = x l := congrArg Subtype.val he
        exact False.elim (hxs l (hv ▸ v.property))
      · have hw : w.val = x j := (congrArg Subtype.val he).symm
        exact False.elim (hxs j (hw ▸ w.property))
      · exact congrArg Sum.inr (inj (congrArg Subtype.val he))
    have cn := Nat.card_le_card_of_injective ψ hψ
    rw [Nat.card_sum,show Nat.card B = _ from block_size h hb e y s i,
      Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe] at cn
    exact cn
  have each (j : A) :
      Nat.card (Fiber (rev (f j)) e) + (if i = j then #T else 0) ≤ Nat.card (U j) := by
    split
    · next he => subst j; exact extra
    · rw [add_zero,← block_size h hb e y s j]
      exact Nat.card_le_card_of_injective (fun v => ⟨v.val,s,v.property⟩)
        (fun _ _ he => Subtype.ext (congrArg (fun a : U j => a.val) he))
  have hs := sum_le_sum (s := univ) (fun j _ => each j)
  rw [sum_add_distrib,Fintype.sum_ite_eq] at hs
  have hu : (∑ j, Nat.card (U j)) + 1 ≤ Fintype.card X + Fintype.card A :=
    union_bound h hb y
  have htS : #T = #S - 1 := card_erase_of_mem hiS
  omega

end Orth.Dense

