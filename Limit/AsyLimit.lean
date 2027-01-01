import Uniform
import FillPairs
import Mathlib.Topology.Algebra.Ring.Real

/-!
The maximum is taken over actual sets of operations, including for
the degenerate carrier sizes. Transporting operations along a bijection
preserves these sizes. The final theorem isolates the remaining lower
bound on primes congruent to three modulo four.
-/

namespace Orth.Asy
open Function Filter Topology

def sizes (X : Type*) : Set ℕ :=
  {m | ∃ S : Set (Op X), allowable S ∧ S.ncard = m}

noncomputable def maximum (n : ℕ) : ℕ := sSup (sizes (Fin n))

private theorem sizes_subset {X Y : Type*} (e : Y ≃ X) : sizes X ⊆ sizes Y := by
  rintro n ⟨S,hS,rfl⟩
  let d (f : Op X) (y z : Y) := e.symm (f (e y) (e z))
  have hd : Injective d := by
    intro f g he
    funext x y
    have hv := congrFun (congrFun he (e.symm x)) (e.symm y)
    simpa only [d,Equiv.apply_symm_apply,Equiv.symm_apply_eq] using hv
  refine ⟨Set.range (fun f : S => d f.val),⟨?_,?_⟩,?_⟩
  · rintro _ ⟨f,rfl⟩ x y z
    simp only [d,Equiv.apply_symm_apply,hS.1 _ f.property]
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ hfg
    have neq : f.val ≠ g.val := fun h => hfg (congrArg d h)
    exact (Equiv.prodCongr e.symm e.symm).bijective.comp
      ((hS.2 _ f.property _ g.property neq).comp (Equiv.prodCongr e e).bijective)
  · exact Set.ncard_range_of_injective (hd.comp Subtype.val_injective)

theorem sizes_equiv {X Y : Type*} (e : X ≃ Y) : sizes X = sizes Y :=
  Set.Subset.antisymm (sizes_subset e.symm) (sizes_subset e)

/-- The maximum exists and depends only on the carrier cardinality. -/
theorem maximum_spec {X : Type*} [Fintype X] {n : ℕ} (hn : Fintype.card X = n) :
    IsGreatest {m : ℕ | ∃ S : Set (Op X), allowable S ∧ S.ncard = m} (maximum n) := by
  classical
  change IsGreatest (sizes X) (maximum n)
  unfold maximum
  rw [← sizes_equiv (Fintype.equivFinOfCardEq hn)]
  have hne : (sizes X).Nonempty := by
    refine ⟨0,∅,⟨?_,?_⟩,Set.ncard_empty _⟩ <;> simp
  have hbd : BddAbove (sizes X) := by
    refine ⟨(Set.univ : Set (Op X)).ncard,?_⟩
    rintro _ ⟨S,_,rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _)
  exact ⟨Nat.sSup_mem hne hbd,fun _ h => le_csSup hbd h⟩

theorem le_maximum {X : Type*} [Fintype X] {n : ℕ} (hn : Fintype.card X = n)
    {S : Set (Op X)} (h : allowable S) : S.ncard ≤ maximum n :=
  (maximum_spec hn).2 ⟨S,h,rfl⟩

theorem maximum_upper {p : ℕ} (hp : Nat.Prime p) :
    maximum (p^4) + 6*p ≤ 3*p^2 + 18 := by
  obtain ⟨S,hS,hc⟩ := (maximum_spec (Fintype.card_fin (p^4))).1
  rw [← hc]
  exact uniform_upper hp (Fintype.card_fin _) S hS

theorem maximum_lower_one {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    3*p^2 + 10 ≤ maximum (p^4) + 10*p := by
  obtain ⟨S,hS,hc⟩ := (problem15_7_uniform hp hp1 (Fintype.card_fin (p^4))).1
  exact hc.trans (Nat.add_le_add_right (le_maximum (Fintype.card_fin _) hS) _)

/-- There are arbitrarily large primes along the filter used below. -/
theorem prime_filter_neBot : (atTop ⊓ principal {p : ℕ | p.Prime}).NeBot :=
  frequently_iff_neBot.mp (frequently_atTop.mpr Nat.exists_infinite_primes)

/-- The convergence proof uses the supplied asymptotic estimate only
on the primes congruent to 3 modulo 4. -/
theorem maximum_tendsto
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 3 → N ≤ p →
      ∃ S : Set (Op (Fin (p^4))), allowable S ∧ (3-ε)*(p:ℝ)^2 ≤ S.ncard) :
    Tendsto (fun p : ℕ => (maximum (p^4) : ℝ) / (p:ℝ)^2)
      (atTop ⊓ principal {p | p.Prime}) (𝓝 3) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (by linarith)
  obtain ⟨K,hK⟩ := exists_nat_gt (20/ε)
  rw [eventually_inf_principal,eventually_atTop]
  refine ⟨N+K+3,?_⟩
  intro p hp hprime
  change p.Prime at hprime
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hprime.pos
  have hp2 : 0 < (p:ℝ)^2 := sq_pos_of_pos hp0
  have hu : (maximum (p^4) : ℝ) / (p:ℝ)^2 ≤ 3 := by
    apply (div_le_iff₀ hp2).mpr
    have hupper := maximum_upper hprime
    exact_mod_cast (show maximum (p^4) ≤ 3*p^2 by omega)
  have hl : 3-ε/2 ≤ (maximum (p^4) : ℝ) / (p:ℝ)^2 := by
    apply (le_div_iff₀ hp2).mpr
    by_cases h1 : p % 4 = 1
    · have hb : 3*(p:ℝ)^2 + 10 ≤ (maximum (p^4) : ℝ) + 10*p := by
        exact_mod_cast maximum_lower_one hprime h1
      have hlarge : 20/ε < (p:ℝ) :=
        hK.trans_le (Nat.cast_le.mpr (by omega))
      have hlarge' := (div_lt_iff₀ he).mp hlarge
      linarith only [hb,mul_lt_mul_of_pos_right hlarge' hp0]
    · have h3 : p % 4 = 3 := by
        have := hprime.eq_two_or_odd
        omega
      obtain ⟨S,hS,hcard⟩ := hN p hprime h3 (by omega)
      exact hcard.trans (Nat.cast_le.mpr (le_maximum (Fintype.card_fin _) hS))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hu,hl]

end Orth.Asy
