import OrthTrace

/-!
Arithmetical restrictions on the three parameters of an orthogonal pair.
-/
namespace Orth
open Function OrthCost

variable {X A : Type*} [Fintype X] {f g : Op X}

omit [Fintype X] in
theorem Pair.rev (h : Pair f g) : Pair (OrthCost.rev f) (OrthCost.rev g) :=
  h.comp (Equiv.prodComm X X).bijective

theorem next_in {x e : X} (af : Assoc f) (bf : Balanced f) (hx : x ∈ Row f e)
    (y : X) : f x y ∈ Row f e := by
  rw [← row_eq af bf hx]
  exact ⟨_,rfl⟩

theorem rows_count (af : Assoc f) (ag : Assoc g) (bf : Balanced f) (bg : Balanced g)
    (h : Pair f g) (e : X) :
    Nat.card ((Row f e ∩ Row g e : Set X)) * Nat.card X =
      Nat.card (Row f e) * Nat.card (Row g e) := by
  let D := ↥(Row f e ∩ Row g e : Set X)
  let v (a : D × X) : Row f e × Row g e :=
    (⟨f a.1.val a.2,next_in af bf a.1.property.1 _⟩,
     ⟨g a.1.val a.2,next_in ag bg a.1.property.2 _⟩)
  have hv : Bijective v := by
    constructor
    · rintro ⟨x,y⟩ ⟨u,w⟩ he
      have hk : (x.val,y) = (u.val,w) := h.1 (Prod.ext
        (congrArg Subtype.val (congrArg Prod.fst he)) (congrArg Subtype.val (congrArg Prod.snd he)))
      exact Prod.ext (Subtype.ext (Prod.mk.inj hk).1) (Prod.mk.inj hk).2
    · rintro ⟨x,y⟩
      obtain ⟨⟨u,w⟩,he⟩ := h.2 (x.val,y.val)
      have hf : f u w = x.val := (Prod.mk.inj he).1
      have hg : g u w = y.val := (Prod.mk.inj he).2
      have hu : u ∈ Row f e ∩ Row g e :=
        ⟨back af bf (y := w) (by rw [hf]; exact x.property),
        back ag bg (y := w) (by rw [hg]; exact y.property)⟩
      exact ⟨(⟨u,hu⟩,w),Prod.ext (Subtype.ext hf) (Subtype.ext hg)⟩
  rw [← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective v hv)

theorem row_dvd (af : Assoc f) (ag : Assoc g) (bf : Balanced f) (bg : Balanced g)
    (h : Pair f g) (e : X) :
    Nat.card (Fiber f e) * Nat.card (Fiber g e) ∣ Nat.card X := by
  let _ : Nonempty X := ⟨e⟩
  refine ⟨Nat.card ↥(Row f e ∩ Row g e : Set X),Nat.mul_right_cancel (Nat.card_pos (α := X)) ?_⟩
  rw [mul_assoc _ (Nat.card ↥(Row f e ∩ Row g e : Set X)),rows_count af ag bf bg h e,
    mul_mul_mul_comm, factor af bf e, factor ag bg e]

theorem row_as (af : Assoc f) (bf : Balanced f) (e : X) :
    Nat.card (Row f e) = Nat.card (Fiber (OrthCost.rev f) e) *
      Nat.card (Intersection f e) := by
  have : 0 < Nat.card (Fiber f e) := Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩
  apply Nat.eq_of_mul_eq_mul_left this
  rw [factor af bf e,← mul_assoc,triple_factor af bf e]

theorem cancel_count {a b c d n k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : k * (a*c) * (b*d) = n*a*b) : c*d*k = n := by
  apply Nat.mul_right_cancel hb
  apply Nat.mul_right_cancel ha
  calc
    _ = k*(a*c)*(b*d) := by ring
    _ = n*a*b := h
    _ = _ := by ring

def OccursOnce (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n

theorem at_most_three {a b c : A → ℕ} [Fintype A] {n : ℕ}
    (hn : OccursOnce n) (prod : ∀ i, a i * b i * c i = n)
    (ha : ∀ i j, i ≠ j → a i * a j ∣ n) (hb : ∀ i j, i ≠ j → b i * b j ∣ n)
    (hc : ∀ i j, i ≠ j → c i * c j ∣ n) : Fintype.card A ≤ 3 := by
  obtain ⟨p,hp,hd,he⟩ := hn
  let d (i : A) : Fin 3 := if p ∣ a i then 0 else if p ∣ b i then 1 else 2
  have bad {x y : ℕ} (hxy : x*y ∣ n) (hx : p ∣ x) (hy : p ∣ y) : False :=
    he (by rw [pow_two]; exact dvd_trans (Nat.mul_dvd_mul hx hy) hxy)
  have third (i) (hx : ¬ p ∣ a i) (hy : ¬ p ∣ b i) : p ∣ c i := by
    have hi := hd
    rw [← prod i] at hi
    exact (hp.dvd_mul.mp hi).resolve_left (fun h => (hp.dvd_mul.mp h).elim hx hy)
  have inj : Injective d := by
    intro i j eq
    by_contra ne
    unfold d at eq
    split_ifs at eq <;> try contradiction
    · exact bad (ha i j ne) (by assumption) (by assumption)
    · exact bad (hb i j ne) (by assumption) (by assumption)
    · exact bad (hc i j ne) (third i (by assumption) (by assumption))
        (third j (by assumption) (by assumption))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective d inj

theorem common (af : Assoc f) (ag : Assoc g) (h : Pair f g) (e : X) :
    Nat.card (Intersection f e) * Nat.card (Intersection g e) *
      Nat.card {x // f x x = x ∧ g x x = x} = Nat.card X := by
  have ht := trace_count af ag h e
  rw [row_as af h.balanced e,row_as ag h.symm.balanced e] at ht
  exact cancel_count (Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩)
    (Nat.card_pos_iff.mpr ⟨⟨⟨e,rfl⟩⟩,inferInstance⟩) ht

variable [Fintype A] {m : A → Op X}

theorem once_upper (hn : OccursOnce (Fintype.card X)) (hm : Family m) :
    Fintype.card A ≤ 3 := by
  by_cases hk : 1 < Fintype.card A
  · have hx : 0 < Fintype.card X := by
      obtain ⟨p,_,_,h⟩ := hn
      exact Nat.pos_of_ne_zero (by intro e; rw [e] at h; exact h (dvd_zero _))
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp hx
    have hb (i : A) : Balanced (m i) := balanced hm hk i
    rw [← Nat.card_eq_fintype_card] at hn
    refine at_most_three (a := fun i => Nat.card (Fiber (m i) e))
      (b := fun i => Nat.card (Fiber (OrthCost.rev (m i)) e))
      (c := fun i => Nat.card (Intersection (m i) e)) hn
      (fun i => triple_factor (hm.1 i) (hb i) e) ?_ ?_ ?_
    · exact fun i j h => row_dvd (hm.1 i) (hm.1 j) (hb i) (hb j) (hm.2 i j h) e
    · exact fun i j h => row_dvd (Assoc.rev_op (hm.1 i)) (Assoc.rev_op (hm.1 j))
        (hb i).rev_op (hb j).rev_op (hm.2 i j h).rev e
    · exact fun i j h => ⟨_,(common (hm.1 i) (hm.1 j) (hm.2 i j h) e).symm⟩
  omega

theorem once_maximum (hn : OccursOnce (Fintype.card X)) :
    IsGreatest {n : ℕ | ∃ f : Fin n → Op X, Family f} 3 := by
  refine ⟨three_lower ?_,?_⟩
  · obtain ⟨p,_,_,h⟩ := hn
    exact Nat.pos_of_ne_zero (by intro e; rw [e] at h; exact h (dvd_zero _))
  rintro n ⟨f,hf⟩
  simpa only [Fintype.card_fin] using once_upper hn hf

end Orth
