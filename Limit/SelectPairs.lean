import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
Selection with disjoint pairs of blockers. Color a finite set with m colors,
delete color zero, and discard every point with no fully deleted pair.
An injection bounds the number of colorings missing all pairs at a point:
recolor a chosen pair to zero and record its old colors. The new coloring
has exactly one fully deleted pair, so the index can be recovered.
-/

namespace Orth.Asy
open Function Finset

variable {A I C : Type*}

private def Miss (l r : I → A) (z : C) (t : A → C) : Prop :=
  ∀ i, ¬(t (l i) = z ∧ t (r i) = z)

private theorem delete_count [Finite A] [Finite C] (z : C) (a : A) :
    Nat.card {t : A → C // t a = z} * Nat.card C ≤ Nat.card (A → C) := by
  classical
  rw [← Nat.card_prod]
  let put (v : {t : A → C // t a = z} × C) (x : A) := if x = a then v.2 else v.1.val x
  apply Nat.card_le_card_of_injective put
  rintro ⟨t,b⟩ ⟨s,c⟩ he
  refine Prod.ext (Subtype.ext (funext fun x => ?_)) ?_
  · by_cases hx : x = a
    · exact hx.symm ▸ t.property.trans s.property.symm
    simpa only [put,hx,ite_false] using congrFun he x
  · simpa only [put,ite_true] using congrFun he a

private theorem miss_count [Finite A] [Finite I] [Finite C]
    (l r : I → A) (hl : Injective l) (hr : Injective r)
    (hd : ∀ i j, l i ≠ r j) (z : C) :
    Nat.card {t : A → C // Miss l r z t} * (Nat.card I + Nat.card C ^ 2) ≤
      Nat.card (A → C) * Nat.card C ^ 2 := by
  classical
  let Bad := {t : A → C // Miss l r z t}
  let paint (t : Bad) (i : I) (x : A) := if x = l i ∨ x = r i then z else t.val x
  have hit (t : Bad) (i : I) : paint t i (l i) = z ∧ paint t i (r i) = z := by
    simp [paint]
  have uniq (t : Bad) (i j : I) (h : paint t i (l j) = z ∧ paint t i (r j) = z) :
      i = j := by
    by_contra hn
    apply t.property j
    simpa only [paint,hl.ne (Ne.symm hn),hr.ne (Ne.symm hn),hd j i,(hd i j).symm,
      or_self,ite_false] using h
  let out : Bad × (I ⊕ C × C) → (A → C) × C × C
    | (t,.inl i) => (paint t i,t.val (l i),t.val (r i))
    | (t,.inr q) => (t.val,q)
  have inj : Injective out := by
    rintro ⟨t,i|q⟩ ⟨s,j|q'⟩ he
    · have he' : paint t i = paint s j := congrArg Prod.fst he
      have h : i = j := uniq t i j (by rw [he']; exact hit s j)
      subst j
      have hold : (t.val (l i),t.val (r i)) = (s.val (l i),s.val (r i)) :=
        congrArg Prod.snd he
      refine Prod.ext (Subtype.ext (funext fun x => ?_)) rfl
      by_cases hx : x = l i ∨ x = r i
      · rcases hx with rfl | rfl
        · exact (Prod.mk.inj hold).1
        · exact (Prod.mk.inj hold).2
      simpa only [paint,hx,ite_false] using congrFun he' x
    · have he' : paint t i = s.val := congrArg Prod.fst he
      exact (s.property i (by rw [← he']; exact hit t i)).elim
    · have he' : t.val = paint s j := congrArg Prod.fst he
      exact (t.property j (by rw [he']; exact hit s j)).elim
    · have he' : (t.val,q) = (s.val,q') := he
      exact Prod.ext (Subtype.ext (Prod.mk.inj he').1) (congrArg Sum.inr (Prod.mk.inj he').2)
  rw [pow_two,← Nat.card_prod,← Nat.card_sum,← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_le_card_of_injective out inj

private theorem sum_count {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then 1 else 0) = Nat.card {x // P x} := by
  classical
  rw [sum_boole,Nat.cast_id,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem arithmetic {n c d b m q : ℕ} (cover : n ≤ c + d + b)
    (del : d*m ≤ n) (bad : b*q ≤ n*m^2) :
    n * (m*q) ≤ c*m*q + n*(q+m^3) := by
  calc
    _ ≤ (c+d+b)*(m*q) := Nat.mul_le_mul_right _ cover
    _ = c*m*q + (d*m*q + b*q*m) := by ring
    _ ≤ c*m*q + (n*q + n*m^2*m) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ del)
        (Nat.mul_le_mul_right _ bad)) _
    _ = _ := by ring

variable [Fintype A] [Fintype I]

/-- A weighted estimate, allowing the larger denominator k + m². -/
theorem select_weight [Nonempty I] (L R : A → I → A)
    (hl : ∀ a, Injective (L a)) (hr : ∀ a, Injective (R a))
    (hd : ∀ a i j, L a i ≠ R a j) (m : ℕ) (hm : 0 < m)
    (q : ℕ) (hq : q ≤ Fintype.card I + m^2) :
    ∃ S : Finset A, ∃ f : A → I,
      (∀ a ∈ S, L a (f a) ∉ S ∧ R a (f a) ∉ S) ∧
      Fintype.card A * m * q ≤ S.card * m * q + Fintype.card A * (q + m^3) := by
  classical
  let z : Fin m := ⟨0,hm⟩
  let _ : Nonempty (A → Fin m) := ⟨fun _ => z⟩
  let keep (a : A) (t : A → Fin m) := t a ≠ z ∧ ¬ Miss (L a) (R a) z t
  have point (a : A) :
      (∑ _t : A → Fin m, m*q) ≤
        ∑ t : A → Fin m, ((if keep a t then 1 else 0)*m*q + (q + m^3)) := by
    have per (t : A → Fin m) :
        1 ≤ (if keep a t then 1 else 0) + (if t a = z then 1 else 0) +
          (if Miss (L a) (R a) z t then 1 else 0) := by
      unfold keep
      split_ifs <;> first | omega | tauto
    have cover := sum_le_sum (s := univ) (fun t _ => per t)
    rw [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,
      sum_count,sum_count,sum_count,← Nat.card_eq_fintype_card] at cover
    have del := delete_count z a
    have bad := miss_count (L a) (R a) (hl a) (hr a) (hd a) z
    have cm : Nat.card (Fin m) = m := by rw [Nat.card_eq_fintype_card,Fintype.card_fin]
    rw [cm] at del bad
    rw [Nat.card_eq_fintype_card (α := I)] at bad
    rw [sum_const,sum_add_distrib,← sum_mul,← sum_mul,sum_count,sum_const,
      card_univ,smul_eq_mul,smul_eq_mul,← Nat.card_eq_fintype_card]
    exact arithmetic cover del ((Nat.mul_le_mul_left _ hq).trans bad)
  have total := sum_le_sum (s := univ) (fun a _ => point a)
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun a t =>
    (if keep a t then 1 else 0)*m*q + (q+m^3))] at total
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty total
  let S := univ.filter (fun a => keep a t)
  have assign (a : A) : ∃ i, a ∈ S → L a i ∉ S ∧ R a i ∉ S := by
    by_cases ha : a ∈ S
    · have hn := (mem_filter.mp ha).2.2
      unfold Miss at hn
      obtain ⟨i,hi⟩ := not_forall.mp hn
      obtain ⟨hu,hv⟩ := not_not.mp hi
      exact ⟨i,fun _ => ⟨fun he => (mem_filter.mp he).2.1 hu,
        fun he => (mem_filter.mp he).2.1 hv⟩⟩
    exact ⟨Classical.arbitrary I,fun he => (ha he).elim⟩
  choose f hf using assign
  refine ⟨S,f,hf,?_⟩
  rw [sum_const,sum_add_distrib,← sum_mul,← sum_mul,sum_boole,Nat.cast_id,sum_const,
    card_univ,smul_eq_mul,smul_eq_mul,← Nat.mul_assoc] at ht
  exact ht

/-- Select labels so that each selected label has a choice whose two
blockers are both outside the selection. -/
theorem select {k : ℕ} (hk : 0 < k) (hi : Fintype.card I = k) (L R : A → I → A)
    (hl : ∀ a, Injective (L a)) (hr : ∀ a, Injective (R a))
    (hd : ∀ a i j, L a i ≠ R a j) (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset A, ∃ f : A → I,
      (∀ a ∈ S, L a (f a) ∉ S ∧ R a (f a) ∉ S) ∧
      Fintype.card A * m * k ≤ S.card * m * k + Fintype.card A * (k + m^3) := by
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact select_weight L R hl hr hd m hm k (by omega)

end Orth.Asy
