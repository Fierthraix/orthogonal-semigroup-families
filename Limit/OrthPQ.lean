import OrthPrime
import OrthCubeUpper

/-! Exact maximum in Problem 15.7 for the product of two distinct primes.
Classify operations by small row images, small column images and the remaining
case. An operation of the third kind either has a universal commuting element
or partitions the base set into p commuting classes. -/

namespace Orth

open Function OrthCost

namespace PQ

variable {X : Type*} [Fintype X] {f g : Op X} {p q : ℕ}

private theorem row_card_le (ha : Assoc f) (hb : Balanced f) (x y : X) :
    Nat.card (Row f x) ≤ Nat.card (Row f y) := by
  let l : Row f x → Row f y := fun b => ⟨f y b.val,b.val,rfl⟩
  exact Nat.card_le_card_of_injective l (fun a b h =>
    Subtype.ext (cancel ha hb y x a.property b.property (congrArg Subtype.val h)))

private theorem same_row_size (ha : Assoc f) (hb : Balanced f) (x y : X) :
    Nat.card (Row f x) = Nat.card (Row f y) :=
  le_antisymm (row_card_le ha hb x y) (row_card_le ha hb y x)

theorem same_inter_size (ha : Assoc f) (hb : Balanced f) (x y : X) :
    Nat.card (Intersection f x) = Nat.card (Intersection f y) := by
  let _ : Nonempty X := ⟨x⟩
  apply Nat.mul_right_cancel (Nat.card_pos (α := X))
  rw [intersection_size ha hb x,intersection_size ha hb y,
    same_row_size ha hb x y,same_row_size ha.rev_op hb.rev_op x y]

private theorem full_commuter (ha : Assoc f) (hb : Balanced f) (e : X)
    (hc : Nat.card (Intersection f e) = Nat.card X) :
    ∃ u, ∀ x, f u x = f x u := by
  have hall (x : X) : x ∈ Intersection f e := by
    have h : Bijective (@Subtype.val X (fun a => a ∈ Intersection f e)) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hc⟩
    obtain ⟨y,rfl⟩ := h.2 x
    exact y.property
  obtain ⟨u,hu⟩ := (hall e).2
  change f u e = e at hu
  refine ⟨u,fun x => ?_⟩
  have hx : f u x = x := by
    obtain ⟨y,rfl⟩ := (hall x).1
    rw [← ha,hu]
  rw [hx]
  exact cancel ha.rev_op hb.rev_op e e (hall x).2 (hall (f x u)).2
    (show f x e = f (f x u) e by rw [ha,hu])

/-- Each right ideal has a representative in a fixed diagonal fiber. -/
private theorem representative (ha : Assoc f) (hb : Balanced f) (e x : X) :
    ∃ b : Fiber f e, b.val ∈ Row f x := by
  have he : f e e ∈ Row f (f e x) := by
    rw [row_eq ha hb (x := e) (y := f e x) ⟨x,rfl⟩]
    exact ⟨e,rfl⟩
  obtain ⟨t,ht⟩ := he
  exact ⟨⟨f x t,(ha e x t).symm.trans ht⟩, t,rfl⟩

private theorem inter_comm (ha : Assoc f) (hb : Balanced f) (hq : Nat.Prime q)
    (x : X) (hc : Nat.card (Intersection f x) = q) {y : X} (hy : y ∈ Intersection f x) :
    f x y = f y x := by
  let op (a b : Intersection f x) : Intersection f x :=
    ⟨f a.val b.val, (Set.ext_iff.mp (row_eq ha hb a.property.1) _).mp ⟨b.val,rfl⟩,
      (Set.ext_iff.mp (row_eq ha.rev_op hb.rev_op b.property.2) _).mp ⟨a.val,rfl⟩⟩
  have hA : Assoc op := fun a b c => Subtype.ext (ha _ _ _)
  have hl (a : Intersection f x) : Injective (op a) := by
    intro b c he
    exact Subtype.ext (cancel ha hb a.val x b.property.1 c.property.1 (congrArg Subtype.val he))
  have hr (a : Intersection f x) : Injective (fun b => op b a) := by
    intro b c he
    exact Subtype.ext (cancel ha.rev_op hb.rev_op a.val x b.property.2 c.property.2
      (congrArg Subtype.val he))
  exact congrArg Subtype.val (latin_comm hq (.inl hc) op hA hl hr
    ⟨x,self_mem ha hb x,self_mem ha.rev_op hb.rev_op x⟩ ⟨y,hy⟩)

private theorem row_match (ha : Assoc f) (hb : Balanced f) {x y b : X}
    (hx : b ∈ Row f x) (hy : b ∈ Row f y) : y ∈ Row f x := by
  rw [← row_eq ha hb hx,row_eq ha hb hy]
  exact self_mem ha hb y

private theorem labels (ha : Assoc f) (hb : Balanced f) (hq : Nat.Prime q) (e : X)
    (hc : Nat.card (Intersection f e) = q) :
    ∃ l : X → Fiber f e × Fiber (rev f) e, ∀ x y, l x = l y → f x y = f y x := by
  choose r hr using representative ha hb e
  choose s hs using representative ha.rev_op hb.rev_op e
  refine ⟨fun x => (r x,s x),fun x y he => ?_⟩
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  apply inter_comm ha hb hq x ((same_inter_size ha hb x e).trans hc)
  exact ⟨row_match ha hb (hr x) (he₁.symm ▸ hr y),
    row_match ha.rev_op hb.rev_op (hs x) (he₂.symm ▸ hs y)⟩

/-- If both images are large, then either there is a universal commuter,
or all elements belong to nontrivial commuting classes with p labels. -/
private def Large (f : Op X) (p : ℕ) : Prop :=
  (∃ u, ∀ x, f u x = f x u) ∨
  ((∀ x, ∃ y, x ≠ y ∧ f x y = f y x) ∧
    ∃ l : X → Fin p, ∀ x y, l x = l y → f x y = f y x)

private theorem small_fiber {a r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (he : a*r = p*q) (hr : p < r) : ¬ q ∣ a := by
  intro hd
  have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*r by
    rw [he]; exact Nat.mul_pos hp.pos hq.pos)
  have hle := Nat.mul_le_mul_right r (Nat.le_of_dvd ha hd)
  rw [he,mul_comm p q] at hle
  exact (Nat.mul_lt_mul_of_pos_left hr hq.pos).not_ge hle

private theorem large (ha : Assoc f) (hb : Balanced f) (e : X)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hn : Nat.card X = p*q)
    (hr : p < Nat.card (Row f e)) (hl : p < Nat.card (Row (rev f) e)) :
    Large f p := by
  have h1 := small_fiber hp hq ((factor ha hb e).trans hn) hr
  have h2 := small_fiber hp hq ((factor ha.rev_op hb.rev_op e).trans hn) hl
  have ht := (triple_factor ha hb e).trans hn
  have hd : q ∣ Nat.card (Intersection f e) := by
    refine (hq.dvd_mul.mp (ht.symm ▸ dvd_mul_left q p : q ∣
      Nat.card (Fiber f e) * Nat.card (Fiber (rev f) e) *
        Nat.card (Intersection f e))).resolve_left ?_
    exact fun h => (hq.dvd_mul.mp h).elim h1 h2
  obtain ⟨k,hk⟩ := hd
  have hrk : Nat.card (Fiber f e) * Nat.card (Fiber (rev f) e) * k = p :=
    Nat.mul_right_cancel hq.pos (by rw [mul_assoc,mul_comm k q,← hk,ht])
  rcases (Nat.dvd_prime hp).mp ⟨_,hrk.symm.trans (mul_comm _ k)⟩ with hk' | hk'
  · rw [hk',mul_one] at hrk hk
    right
    constructor
    · intro x
      have hc := (same_inter_size ha hb x e).trans hk
      let _ : Nontrivial (Intersection f x) :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; exact hq.one_lt)
      let z : Intersection f x := ⟨x,self_mem ha hb x,self_mem ha.rev_op hb.rev_op x⟩
      obtain ⟨y,hy⟩ := exists_ne z
      exact ⟨y.val,fun he => hy (Subtype.ext he.symm),inter_comm ha hb hq x hc y.property⟩
    · obtain ⟨l,hl⟩ := labels ha hb hq e hk
      let i : Fiber f e × Fiber (rev f) e ≃ Fin p :=
        Finite.equivFinOfCardEq (by rw [Nat.card_prod,hrk])
      exact ⟨i ∘ l,fun x y he => hl x y (i.injective he)⟩
  · rw [hk',mul_comm q p,← hn] at hk
    exact .inl (full_commuter ha hb e hk)

omit [Fintype X] in
private theorem neighbor [Nontrivial X] (hf : Large f p) (x : X) :
    ∃ y, x ≠ y ∧ f x y = f y x := by
  rcases hf with ⟨u,hu⟩ | ⟨h,_⟩
  · by_cases he : x = u
    · obtain ⟨z,hz⟩ := exists_ne u
      exact he.symm ▸ (show ∃ y, u ≠ y ∧ f u y = f y u from ⟨z,hz.symm,hu z⟩)
    exact ⟨u,he,(hu x).symm⟩
  exact h x

omit [Fintype X] in
private theorem commute_equal (h : Pair f g) {x y : X}
    (hf : f x y = f y x) (hg : g x y = g y x) : x = y :=
  congrArg Prod.fst (h.1 (show (f x y,g x y) = (f y x,g y x) from Prod.ext hf hg)
    (a₁ := (x,y)) (a₂ := (y,x)))

omit [Fintype X] in
private theorem no_large_pair [Nontrivial X] (hn : p*p < Nat.card X)
    (h : Pair f g) (hf : Large f p) (hg : Large g p) : False := by
  rcases hf with ⟨x,hx⟩ | ⟨ha,l,hl⟩
  · obtain ⟨y,hne,hy⟩ := neighbor hg x
    exact hne (commute_equal h (hx y) hy)
  rcases hg with ⟨x,hx⟩ | ⟨_,s,hs⟩
  · obtain ⟨y,hne,hy⟩ := ha x
    exact hne (commute_equal h hy (hx y))
  let t (x : X) := (l x,s x)
  have ht : Injective t := fun x y he =>
    commute_equal h (hl x y (Prod.mk.inj he).1) (hs x y (Prod.mk.inj he).2)
  have hle := Nat.card_le_card_of_injective t ht
  rw [Nat.card_prod,Nat.card_fin] at hle
  exact hn.not_ge hle

private theorem no_small_pair (hn : p*p < Nat.card X) (h : Pair f g) (e : X)
    (hf : Nat.card (Row f e) ≤ p) (hg : Nat.card (Row g e) ≤ p) : False := by
  let t (x : X) : Row f e × Row g e := (⟨f e x,x,rfl⟩,⟨g e x,x,rfl⟩)
  have ht : Injective t := by
    intro x y he
    have eq : (e,x) = (e,y) := h.1 (Prod.ext
      (congrArg Subtype.val (Prod.mk.inj he).1)
      (congrArg Subtype.val (Prod.mk.inj he).2))
    exact (Prod.mk.inj eq).2
  have hle := Nat.card_le_card_of_injective t ht
  rw [Nat.card_prod] at hle
  exact hn.not_ge (hle.trans (Nat.mul_le_mul hf hg))

end PQ

open PQ

theorem pq_upper {A X : Type*} [Fintype X] [Fintype A] {f : A → Op X}
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q)
    (hn : Fintype.card X = p*q) (h : Family f) : Fintype.card A ≤ 3 := by
  by_cases ha : 1 < Fintype.card A
  · have hc := (Nat.card_eq_fintype_card (α := X)).trans hn
    have hsize : p*p < Nat.card X := by
      rw [hc]
      exact Nat.mul_lt_mul_of_pos_left hlt hp.pos
    let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
      (lt_trans (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le) hsize)
    obtain ⟨e⟩ := (inferInstance : Nonempty X)
    let c (i : A) : Fin 3 :=
      if Nat.card (Row (f i) e) ≤ p then 0
      else if Nat.card (Row (rev (f i)) e) ≤ p then 1 else 2
    have hi : Injective c := by
      intro i j hij
      by_contra hne
      have hpair := h.2 i j hne
      have hr : Pair (rev (f i)) (rev (f j)) := hpair.comp (Equiv.prodComm X X).bijective
      unfold c at hij
      split_ifs at hij <;> try contradiction
      · exact no_small_pair hsize hpair e (by assumption) (by assumption)
      · exact no_small_pair hsize hr e (by assumption) (by assumption)
      · exact no_large_pair hsize hpair
          (large (h.1 i) (balanced h ha i) e hp hq hc (by omega) (by omega))
          (large (h.1 j) (balanced h ha j) e hp hq hc (by omega) (by omega))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hi
  omega

/-- The maximum is three on every set of order the product of two distinct primes. -/
theorem pq_maximum {X : Type*} [Fintype X] {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hn : Fintype.card X = p*q) :
    IsGreatest {n : ℕ | ∃ f : Fin n → Op X, Family f} 3 := by
  refine ⟨three_lower (by rw [hn]; exact Nat.mul_pos hp.pos hq.pos),?_⟩
  rintro n ⟨f,hf⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [Fintype.card_fin] using pq_upper hp hq hlt hn hf
  · rw [mul_comm p q] at hn
    simpa only [Fintype.card_fin] using pq_upper hq hp hgt hn hf

end Orth
