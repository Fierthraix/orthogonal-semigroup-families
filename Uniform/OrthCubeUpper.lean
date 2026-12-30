import OrthUpper
import OrthCost

/-!
Upper bound for order p³ in Problem 15.7.
Balance counts the principal right/left ideal intersection. It is a group
under the given operation, so it yields a lower bound on commuting pairs.
-/

namespace OrthCost

open Function Finset

variable {X : Type*} {p : ℕ} {f : X → X → X}

/-- In a group of order p³, each centralizer has order at least p². -/
private theorem cube_group [Group X] [Finite X] (hp : Nat.Prime p)
    (hn : Nat.card X = p^3) (e : X) :
    p^2 ≤ Nat.card {x : X // x * e = e * x} := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases he : e ∈ Subgroup.center X
  · have h : Nat.card X ≤ Nat.card {x : X // x * e = e * x} :=
      Nat.card_le_card_of_injective (fun x => ⟨x,Subgroup.mem_center_iff.mp he x⟩)
        (fun _ _ heq => congrArg Subtype.val heq)
    rw [hn] at h
    exact le_trans (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)) h
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
    (hn.symm ▸ one_lt_pow₀ hp.one_lt (by decide : (3 : ℕ) ≠ 0))
  have hG := IsPGroup.of_card hn
  let _ : Nontrivial (Subgroup.center X) := hG.center_nontrivial
  have hZ : p ≤ Nat.card (Subgroup.center X) := by
    rcases (hG.to_subgroup (Subgroup.center X)).card_eq_or_dvd with h | h
    · exact (Finite.one_lt_card.ne' h).elim
    exact Nat.le_of_dvd Nat.card_pos h
  let H := Subgroup.centralizer ({e} : Set X)
  have hH : Nat.card (Subgroup.center X) < Nat.card H := by
    by_contra! hh
    have eq := Subgroup.eq_of_le_of_card_ge (Subgroup.center_le_centralizer {e}) hh
    apply he
    rw [eq]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl e)
  have hlarge : p^2 ≤ Nat.card H := by
    obtain ⟨d,hd⟩ := (hG.to_subgroup H).exists_card_eq
    have hlt := lt_of_le_of_lt hZ hH
    rw [hd] at hlt ⊢
    apply Nat.pow_le_pow_right hp.pos
    by_contra! h
    have hd1 : p^d ≤ p^1 := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at hd1
    omega
  exact le_trans hlarge <| Nat.card_le_card_of_injective
    (fun x : H => ⟨x.val,Subgroup.mem_centralizer_singleton_iff.mp x.property⟩)
    (fun _ _ heq => Subtype.ext (congrArg (fun y : {x : X // x * e = e * x} => y.val) heq))

private theorem cube_latin [Finite X] (hp : Nat.Prime p) (hn : Nat.card X = p^3)
    (ha : Assoc f) (hl : ∀ a, Injective (f a)) (hr : ∀ a, Injective (fun b => f b a))
    (x : X) : p^2 ≤ Nat.card (CenterAt f x) := by
  obtain ⟨u,hu⟩ := (hr x).bijective_of_finite.2 x
  change f u x = x at hu
  have hleft (a : X) : f u a = a := by
    obtain ⟨b,rfl⟩ := (hl x).bijective_of_finite.2 a
    rw [← ha, hu]
  choose inv hinv using fun a => (hr a).bijective_of_finite.2 u
  let _ : Mul X := ⟨f⟩
  let _ : One X := ⟨u⟩
  let _ : Inv X := ⟨inv⟩
  let _ : Group X := Group.ofLeftAxioms ha hleft hinv
  exact cube_group hp hn x

abbrev Intersection (f : X → X → X) (e : X) := Row f e ∩ Row (rev f) e

variable [Fintype X]

/-- A product belongs to eX ∩ Xe exactly when its two factors belong
to eX and Xe, respectively. Count all preimages by balance. -/
theorem intersection_size (ha : Assoc f) (hb : Balanced f) (e : X) :
    Nat.card (Intersection f e) * Nat.card X =
      Nat.card (Row f e) * Nat.card (Row (rev f) e) := by
  classical
  let R := univ.filter (fun x => x ∈ Row f e)
  let L := univ.filter (fun x => x ∈ Row (rev f) e)
  let H := univ.filter (fun x => x ∈ Intersection f e)
  have eq : R ×ˢ L = univ.filter (fun x : X × X => f x.1 x.2 ∈ H) := by
    ext ⟨x,y⟩
    simp only [R,L,H,mem_product,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hx,hy⟩
      refine ⟨?_,?_⟩
      · rw [← row_eq ha hb hx]
        exact ⟨y,rfl⟩
      · rw [← row_eq ha.rev_op hb.rev_op hy]
        exact ⟨x,rfl⟩
    · exact fun h => ⟨back ha hb (x := x) (y := y) h.1,
        back ha.rev_op hb.rev_op (x := y) (y := x) h.2⟩
  have hc (t : X) :
      (univ.filter fun a : X × X => f a.1 a.2 = t).card = Nat.card X := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hb]
  have h := congrArg Finset.card eq
  rw [← sum_card_fiberwise_eq_card_filter univ H (fun a : X × X => f a.1 a.2),card_product] at h
  simp only [hc,sum_const,smul_eq_mul] at h
  unfold R L H at h
  rw [← Fintype.card_subtype,← Fintype.card_subtype,← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  exact h.symm

/-- The cardinalities of the two diagonal fibers and the group at the
intersection give a factorization of the order. -/
theorem triple_factor (ha : Assoc f) (hb : Balanced f) (e : X) :
    Nat.card (Fiber f e) * Nat.card (Fiber (rev f) e) *
      Nat.card (Intersection f e) = Nat.card X := by
  let _ : Nonempty X := ⟨e⟩
  apply Nat.mul_right_cancel (Nat.card_pos (α := X))
  rw [Nat.mul_assoc,intersection_size ha hb e,mul_mul_mul_comm,factor ha hb e,
    factor ha.rev_op hb.rev_op e]

/-- The group of the intersection gives commuting elements. -/
theorem intersection_center (ha : Assoc f) (hb : Balanced f) (e : X)
    (hp : Nat.Prime p)
    (hs : Nat.card (Intersection f e) = p ∨ Nat.card (Intersection f e) = p^2 ∨
          Nat.card (Intersection f e) = p^3) :
    min (Nat.card (Intersection f e)) (p^2) ≤ Nat.card (CenterAt f e) := by
  let op (x y : Intersection f e) : Intersection f e :=
    ⟨f x.val y.val, (Set.ext_iff.mp (row_eq ha hb x.property.1) _).mp ⟨y.val,rfl⟩,
      (Set.ext_iff.mp (row_eq ha.rev_op hb.rev_op y.property.2) _).mp ⟨x.val,rfl⟩⟩
  have hA : Assoc op := fun x y z => Subtype.ext (ha _ _ _)
  have hl (x : Intersection f e) : Injective (op x) := by
    intro y z he
    exact Subtype.ext (cancel ha hb x.val e y.property.1 z.property.1 (congrArg Subtype.val he))
  have hr (x : Intersection f e) : Injective (fun y => op y x) := by
    intro y z he
    exact Subtype.ext (cancel ha.rev_op hb.rev_op x.val e y.property.2 z.property.2
      (congrArg Subtype.val he))
  let u : Intersection f e := ⟨e,self_mem ha hb e,self_mem ha.rev_op hb.rev_op e⟩
  have hinner : min (Nat.card (Intersection f e)) (p^2) ≤ Nat.card (CenterAt op u) := by
    by_cases h3 : Nat.card (Intersection f e) = p^3
    · exact le_trans (min_le_right _ _) (cube_latin hp h3 hA hl hr u)
    have hd : Nat.card (Intersection f e) = p ∨ Nat.card (Intersection f e) = p^2 :=
      hs.imp_right (fun h => h.resolve_right h3)
    exact le_trans (min_le_left _ _) <| Nat.card_le_card_of_injective
      (fun x => ⟨x,latin_comm hp hd op hA hl hr x u⟩)
      (fun _ _ heq => congrArg Subtype.val heq)
  let g (x : CenterAt op u) : CenterAt f e :=
    ⟨x.val.val, congrArg Subtype.val x.property⟩
  exact le_trans hinner <| Nat.card_le_card_of_injective g
    (fun _ _ heq => Subtype.ext (Subtype.ext (congrArg (fun y : CenterAt f e => y.val) heq)))

private theorem sizes {a : ℕ} (hp : Nat.Prime p) (h : a ∣ p^3) :
    a = 1 ∨ a = p ∨ p^2 ≤ a := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  by_cases hi : 2 ≤ i
  · exact .inr (.inr (Nat.pow_le_pow_right hp.pos hi))
  have ht : i = 0 ∨ i = 1 := by omega
  rcases ht with rfl | rfl <;> simp

theorem cube_cost (hp : Nat.Prime p) (hn : Nat.card X = p^3)
    (ha : Assoc f) (hb : Balanced f) (e : X) :
    3*p ≤ Nat.card {x // f x e = f e e} + Nat.card {x // f e x = f e e} +
      Nat.card {x // f x e = f e x} := by
  change 3*p ≤ Nat.card (Fiber (rev f) e) + Nat.card (Fiber f e) + Nat.card (CenterAt f e)
  have h2 := hp.two_le
  have hsq : 3*p ≤ p^2 + 2 := by nlinarith
  have hc : 0 < Nat.card (CenterAt f e) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  have h3 := (triple_factor ha hb e).trans hn
  have hgt : p^2 ≤ p^3 := Nat.pow_le_pow_right hp.pos (by decide)
  have hr := sizes hp ⟨_,((factor ha hb e).trans hn).symm⟩
  have hl := sizes hp ⟨_,((factor ha.rev_op hb.rev_op e).trans hn).symm⟩
  have hcenter := intersection_center ha hb e hp
  have hpp : p * p^2 = p^3 := by ring
  have hp' := hp.pos
  have hpp' : p^2 * p = p^3 := by ring
  rcases hr with hr | hr | hr <;> rcases hl with hl | hl | hl <;> try omega
  · rw [hr,hl,one_mul,one_mul] at h3
    have h := hcenter (.inr (.inr h3))
    omega
  · rw [hr,hl,one_mul] at h3
    have ht := Nat.eq_of_mul_eq_mul_left hp.pos (h3.trans hpp.symm)
    have h := hcenter (.inr (.inl ht))
    omega
  · rw [hr,hl,mul_one] at h3
    have ht := Nat.eq_of_mul_eq_mul_left hp.pos (h3.trans hpp.symm)
    have h := hcenter (.inr (.inl ht))
    omega
  · rw [hr,hl,← pow_two] at h3
    have ht := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (h3.trans hpp'.symm)
    have h := hcenter (.inl ht)
    omega

end OrthCost

namespace Orth

theorem cube_upper {A X : Type*} [Fintype X] [Fintype A] {f : A → Op X}
    {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^3) (h : Family f) :
    Fintype.card A ≤ p^2+p+1 := by
  by_contra! bad
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by
    rw [hn]; exact pow_pos hp.pos _)
  have hs := sum_bound h e (fun i => OrthCost.cube_cost hp
    (by rw [Nat.card_eq_fintype_card,hn]) (h.1 i) (balanced h (by omega) i) e)
  rw [hn] at hs
  have gt := Nat.mul_lt_mul_of_pos_left bad (show 0 < p-1 by have := hp.two_le; omega)
  have hp1 : p-1+1=p := by have := hp.two_le; omega
  nlinarith [congrArg (· * Fintype.card A) hp1,congrArg (· * (p^2+p+1)) hp1]

end Orth
