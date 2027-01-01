import OrthFourth

/-! Averaging centralizers for a balanced associative operation with
local groups of order p³. -/
namespace Orth.Six
open OrthCost Finset Function

variable {X : Type*} [Fintype X] {f : Op X} {p : ℕ}

/-- Each local group contributes at least p elements commuting with its
entire intersection. -/
private theorem rich_local (hp : Nat.Prime p) (ha : Assoc f) (hb : Balanced f)
    (e : X) (hc : Nat.card (Intersection f e) = p^3) (R : Finset X)
    (hR : ∀ x, x ∈ R ↔ p^3 ≤ Nat.card (CenterAt f x))
    [DecidablePred (fun x => x ∈ Intersection f e)] :
    p ≤ #(R.filter fun x => x ∈ Intersection f e) := by
  let H := ↥(Intersection f e)
  let op (x y : H) : H :=
    ⟨f x.val y.val, (Set.ext_iff.mp (row_eq ha hb x.property.1) _).mp ⟨y.val,rfl⟩,
      (Set.ext_iff.mp (row_eq ha.rev_op hb.rev_op y.property.2) _).mp ⟨x.val,rfl⟩⟩
  have hA : Assoc op := fun x y z => Subtype.ext (ha _ _ _)
  have hl (x : H) : Injective (op x) := by
    intro y z he
    exact Subtype.ext (cancel ha hb x.val e y.property.1 z.property.1 (congrArg Subtype.val he))
  have hr (x : H) : Injective (fun y => op y x) := by
    intro y z he
    exact Subtype.ext (cancel ha.rev_op hb.rev_op x.val e y.property.2 z.property.2
      (congrArg Subtype.val he))
  let u : H := ⟨e,self_mem ha hb e,self_mem ha.rev_op hb.rev_op e⟩
  obtain ⟨o,ho⟩ := (hr u).bijective_of_finite.2 u
  change op o u = u at ho
  have left (x : H) : op o x = x := by
    obtain ⟨v,rfl⟩ := (hl u).bijective_of_finite.2 x
    rw [← hA,ho]
  choose inv hinv using fun a => (hr a).bijective_of_finite.2 o
  let _ : Mul H := ⟨op⟩
  let _ : One H := ⟨o⟩
  let _ : Inv H := ⟨inv⟩
  let _ : Group H := Group.ofLeftAxioms hA left hinv
  let _ : Fact p.Prime := ⟨hp⟩
  change Nat.card H = p^3 at hc
  let _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
    (hc.symm ▸ one_lt_pow₀ hp.one_lt (by decide : (3 : ℕ) ≠ 0))
  have hG := IsPGroup.of_card hc
  let _ : Nontrivial (Subgroup.center H) := hG.center_nontrivial
  have hZ : p ≤ Nat.card (Subgroup.center H) := by
    rcases (hG.to_subgroup (Subgroup.center H)).card_eq_or_dvd with h | h
    · exact (Finite.one_lt_card.ne' h).elim
    exact Nat.le_of_dvd Nat.card_pos h
  have rich (x : Subgroup.center H) : x.val.val ∈ R := by
    rw [hR,← hc]
    let φ (y : H) : CenterAt f x.val.val :=
      ⟨y.val, congrArg Subtype.val (Subgroup.mem_center_iff.mp x.property y)⟩
    exact Nat.card_le_card_of_injective φ
      (fun _ _ eq => Subtype.ext (congrArg (fun v : CenterAt f x.val.val => v.val) eq))
  let ψ (x : Subgroup.center H) : ↥(R.filter fun y => y ∈ Intersection f e) :=
    ⟨x.val.val,mem_filter.mpr ⟨rich x,x.val.property⟩⟩
  have hψ : Injective ψ := by
    intro a b eq
    have h := congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    hZ.trans (Nat.card_le_card_of_injective ψ hψ)

/-- Counting all local groups with multiplicity p³ gives the global
proportion of points whose centralizers have size at least p³. -/
private theorem rich_total (hp : Nat.Prime p) (ha : Assoc f) (hb : Balanced f)
    (hc : ∀ x, Nat.card (Intersection f x) = p^3) (R : Finset X)
    (hR : ∀ x, x ∈ R ↔ p^3 ≤ Nat.card (CenterAt f x)) :
    Fintype.card X ≤ R.card * p^2 := by
  classical
  have sym (x y : X) : x ∈ Intersection f y ↔ y ∈ Intersection f x := by
    have imp (u v : X) (h : u ∈ Intersection f v) : v ∈ Intersection f u := by
      change v ∈ Row f u ∧ v ∈ Row (rev f) u
      rw [row_eq ha hb h.1, row_eq ha.rev_op hb.rev_op h.2]
      exact ⟨self_mem ha hb v, self_mem ha.rev_op hb.rev_op v⟩
    exact ⟨imp _ _,imp _ _⟩
  have cnt (x : X) : #(univ.filter fun y => y ∈ Intersection f x) = p^3 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hc x
  have h := sum_le_sum (s := univ) (fun e _ => rich_local hp ha hb e (hc e) R hR)
  have swap : (∑ e : X, #(R.filter fun x => x ∈ Intersection f e)) =
      ∑ x ∈ R, #(univ.filter fun e => e ∈ Intersection f x) := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun e _ => if_congr (sym x e) rfl rfl))
  rw [swap] at h
  simp only [cnt, sum_const, card_univ, smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_right _ hp.pos
  rw [mul_assoc, ← pow_succ]
  exact h

/-- Every local group has p³ elements. At least one in p² of all points
commutes with its whole local group, and the remaining centralizers
have size at least p². -/
theorem cubic_average (hp : Nat.Prime p) (ha : Assoc f) (hb : Balanced f)
    (e : X) (hc : Nat.card (Intersection f e) = p^3) :
    Fintype.card X * (p^2+p-1) ≤ ∑ x : X, Nat.card (CenterAt f x) := by
  classical
  have sizes (x : X) : Nat.card (Intersection f x) = p^3 :=
    (Profile.intersection_constant ha hb x e).trans hc
  let R := univ.filter (fun x => p^3 ≤ Nat.card (CenterAt f x))
  have hR (x : X) : x ∈ R ↔ p^3 ≤ Nat.card (CenterAt f x) := by simp [R]
  have total := rich_total hp ha hb sizes R hR
  have local_bound (x : X) :
      p^2 + (if x ∈ R then p^2*(p-1) else 0) ≤ Nat.card (CenterAt f x) := by
    split
    · next h =>
      have h1 := Nat.sub_add_cancel hp.pos
      have he : p^2 + p^2*(p-1) = p^3 := by
        rw [add_comm, ← Nat.mul_succ, show (p-1).succ = p from h1, ← pow_succ]
      rw [he]
      exact (hR x).mp h
    · rw [add_zero]
      have h := intersection_center ha hb x hp (.inr (.inr (sizes x)))
      rwa [sizes, min_eq_right (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3))] at h
  have bound := sum_le_sum (s := univ) (fun x _ => local_bound x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, ← mul_assoc] at bound
  rw [Nat.add_sub_assoc hp.pos, mul_add]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right (p-1) total) _).trans bound

end Orth.Six
