import Assembly
import AsyLimit
import Chosen
import Average

/-!
Problem 15.7 of Araújo et al., arXiv:2608.25092.
Asymptotic maximum over all semigroup operations at prime fourth powers.
-/

namespace Orth.Asy
open Filter Topology
variable {p k : ℕ}

private theorem two_ne (hp : 7 ≤ p) [Fact p.Prime] : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)

private theorem number (p : ℕ) [Fact p.Prime] :
    Nat.card (Label (ZMod p)) = 3*p*(p-1) := by
  rw [Nat.card_prod,Nat.card_fin,idx_card,ZMod.card,mul_assoc]

/-- A finite binomial lower bound from synchronized triples. -/
theorem fixed_deletion (hp : p.Prime) (hp7 : 7 ≤ p) (hmod : p % 4 = 3)
    (hk : 2*k = p+1) (m : ℕ) (hm : m ≤ p*(p-1)) :
    (3*p*(p-1)) * ((p*(p-1)-1).choose m - (p*(p-1)-(k+1)).choose m) ≤
      (p*(p-1)).choose m * maximum (p^4) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (2 : ZMod p) := ⟨two_ne hp7⟩
  obtain ⟨t,g,gt⟩ := TripleMatrix.exists_good hp7 hmod
  have ht : Fintype.card (Idx (ZMod p)) = p*(p-1) := by
    rw [← Nat.card_eq_fintype_card,idx_card,ZMod.card]
  obtain ⟨o⟩ := makeOptions g (k := k) (by rw [ZMod.card,hk])
  obtain ⟨S,f,hS,hs⟩ := chosen g gt o (by omega) m (ht.symm ▸ hm)
  rw [ht,← Nat.card_eq_fintype_card (α := Label (ZMod p)),number] at hs
  obtain ⟨U,hU,he⟩ := export_clear g o (X := Fin (p^4))
    (by rw [Fintype.card_fin,ZMod.card]) hS
  exact hs.trans (Nat.mul_le_mul_left _ (he ▸ le_maximum (Fintype.card_fin _) hU))

theorem sharp (hp : p.Prime) (hp7 : 7 ≤ p) (hmod : p % 4 = 3) (hk : 2*k = p+1) :
    ((3*p*(p-1) : ℕ):ℝ)*k / ((k:ℝ)+1) ^ ((1:ℝ)+1/k) ≤ maximum (p^4) := by
  have hkn : k+1 ≤ p*(p-1) := (show k+1 ≤ p by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  exact average_sharp hkn (fixed_deletion hp hp7 hmod hk) (by omega)

/-- The explicit loss, for primes congruent to 3 modulo 4. -/
theorem log_lower (hp : p.Prime) (hp7 : 7 ≤ p) (hmod : p % 4 = 3) :
    3*(p:ℝ)^2 - 6*p*Real.log p - 9*p ≤ maximum (p^4) := by
  have he : 2 * ((p+1)/2) = p+1 := by omega
  exact average_loss hp7 he (fixed_deletion hp hp7 hmod he)

/-- An independent route using pairs of excluded labels and a second moment.
This avoids the synchronized action and the binomial estimate. -/
theorem pair_deletion {X : Type*} [Fintype X] (hn : Fintype.card X = p^4)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hmod : p % 4 = 3)
    (hk : 2*k = p+1) (m : ℕ) (hm : 0 < m) :
    ∃ S : Set (Op X), allowable S ∧
      3*p*(p-1)*m*k ≤ S.ncard*m*k + 3*p*(p-1)*(k + m^3) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (2 : ZMod p) := ⟨two_ne hp7⟩
  obtain ⟨g⟩ := exists_data hp7 hmod
  obtain ⟨o⟩ := makeOptions g (k := k) (by rw [ZMod.card,hk])
  obtain ⟨S,f,hS,hs⟩ := many g o (by rw [ZMod.card,hk]) m hm
  obtain ⟨U,hU,he⟩ := export_clear g o (X := X) (by rw [hn,ZMod.card]) hS
  exact ⟨U,hU,by rw [he]; rwa [number] at hs⟩

/-- The unrestricted maximum divided by p² tends to 3 along the primes. -/
theorem problem15_7_limit :
    Tendsto (fun p : ℕ => (maximum (p^4) : ℝ) / (p:ℝ)^2)
      (atTop ⊓ principal {p | p.Prime}) (𝓝 3) := by
  apply maximum_tendsto
  intro ε he
  obtain ⟨m,N,hm,hN⟩ := rate ε he
  refine ⟨N+7,?_⟩
  intro p hp hmod hn
  have hk : 2*((p+1)/2) = p+1 := by omega
  obtain ⟨S,hS,hb⟩ := pair_deletion (Fintype.card_fin _) hp (by omega) hmod hk m hm
  exact ⟨S,hS,hN _ _ _ (by omega) (by omega) hb⟩

end Orth.Asy
