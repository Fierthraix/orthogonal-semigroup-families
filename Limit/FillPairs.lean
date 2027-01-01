import SelectPairs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Filling a partial matching and converting the finite selection
estimate into an asymptotic lower bound. -/

namespace Orth.Asy

open Function

/-- A partial matching extends to an injection when the target is large enough. -/
theorem fill {I J : Type*} [Fintype I] [Fintype J] (card : Fintype.card I ≤ Fintype.card J)
    (R : I → J → Prop) (hi : ∀ i j j', R i j → R i j' → j = j')
    (hj : ∀ i i' j, R i j → R i' j → i = i') :
    ∃ f : I → J, Injective f ∧ ∀ i j, R i j → f i = j := by
  classical
  let P (i : I) := ∃ j, R i j
  let Q (j : J) := ∃ i, R i j
  choose g hg using fun i : {i // P i} => (i.property : ∃ j, R i.val j)
  let e (i : {i // P i}) : {j // Q j} := ⟨g i,i.val,hg i⟩
  have he : Bijective e := by
    constructor
    · intro i j h
      have heq : g i = g j := congrArg Subtype.val h
      exact Subtype.ext (hj i.val j.val (g i) (hg i) (heq.symm ▸ hg j))
    · rintro ⟨j,i,hij⟩
      let u : {i // P i} := ⟨i,j,hij⟩
      exact ⟨u,Subtype.ext (hi i (g u) j (hg u) hij)⟩
  have hcard : Fintype.card {i // ¬ P i} ≤ Fintype.card {j // ¬ Q j} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,
      Fintype.card_congr (Equiv.ofBijective e he)]
    omega
  obtain ⟨d⟩ := Embedding.nonempty_of_card_le hcard
  let f (i : I) := if h : P i then (e ⟨i,h⟩).val else (d ⟨i,h⟩).val
  refine ⟨f,?_,?_⟩
  · intro i j h
    unfold f at h
    split_ifs at h with h1 h2 h3
    · exact congrArg Subtype.val (he.1 (Subtype.ext h))
    · exact ((d ⟨j,h2⟩).property (h ▸ (e ⟨i,h1⟩).property)).elim
    · exact ((d ⟨i,h1⟩).property (h.symm ▸ (e ⟨j,h3⟩).property)).elim
    · exact congrArg Subtype.val (d.injective (Subtype.ext h))
  · intro i j h
    have hp : P i := ⟨j,h⟩
    unfold f
    rw [dite_eq_left hp]
    exact hi i (g ⟨i,hp⟩) j (hg ⟨i,hp⟩) h

/-- If p is at least m and 2m³, the deficit is at most 9p²/m. -/
private theorem finite_rate {m p k s : ℕ} (hm : 0 < m)
    (hp : 2*m^3 + m ≤ p) (hk : p ≤ 2*k)
    (h : 3*p*(p-1)*m*k ≤ s*m*k + 3*p*(p-1)*(k + m^3)) :
    3*p^2*m ≤ s*m + 9*p^2 := by
  have hb : 3*p*(p-1)*m*k ≤ (s*m + 2*(3*p*(p-1))) * k := by
    calc
      _ ≤ s*m*k + 3*p*(p-1)*(k + m^3) := h
      _ ≤ s*m*k + 3*p*(p-1)*(2*k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by ring
  have ht := Nat.le_of_mul_le_mul_right hb (by omega)
  have hm' := Nat.mul_le_mul_left p (show m ≤ p by omega)
  have hp' := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have he := congrArg (fun t => p*t*m) (Nat.sub_add_cancel (show 1 ≤ p by omega))
  nlinarith only [ht,hm',hp',he]

/-- Choose the number of colors first, then take p large enough that
each label offers at least m³ candidate pairs. -/
theorem rate (ε : ℝ) (he : 0 < ε) :
    ∃ m N : ℕ, 0 < m ∧ ∀ p k s : ℕ, N ≤ p → p ≤ 2*k →
      3*p*(p-1)*m*k ≤ s*m*k + 3*p*(p-1)*(k + m^3) → (3-ε)*(p:ℝ)^2 ≤ s := by
  obtain ⟨m,h⟩ := exists_nat_gt (9/ε)
  have hε := (div_lt_iff₀ he).mp h
  have hm : 0 < m := by
    by_contra! hn
    have hz : m = 0 := by omega
    simp [hz] at hε
    linarith only [hε]
  refine ⟨m,2*m^3+m,hm,?_⟩
  intro p k s hp hk hs
  have ht : 3*(p:ℝ)^2*m ≤ (s:ℝ)*m + 9*(p:ℝ)^2 := by
    exact_mod_cast finite_rate hm hp hk hs
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) from Nat.cast_pos.mpr hm)
  linarith only [ht,mul_le_mul_of_nonneg_right hε.le (sq_nonneg (p:ℝ))]

end Orth.Asy
