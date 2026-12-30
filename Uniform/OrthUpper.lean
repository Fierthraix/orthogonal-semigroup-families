import Orth
import OrthCost
import Mathlib.Tactic.Linarith

namespace Orth
open Function Finset

variable {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

omit [Fintype X] in
theorem balanced (h : Family f) (hn : 1 < Fintype.card A) (i : A) (z : X) :
    Nat.card {a : X × X // f i a.1 a.2 = z} = Nat.card X := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  let g := Equiv.ofBijective _ (h.2 i j hj.symm)
  exact Nat.card_congr
    (show {a : X × X // f i a.1 a.2 = z} ≃ X from
      { toFun := fun a => f j a.val.1 a.val.2
        invFun := fun b => ⟨g.symm (z,b),congrArg Prod.fst (g.apply_symm_apply (z,b))⟩
        left_inv := by
          rintro ⟨a,rfl⟩
          exact Subtype.ext (g.symm_apply_apply a)
        right_inv := fun b => congrArg Prod.snd (g.apply_symm_apply (z,b)) })

theorem collision (h : Family f) (e : X) (l r : X → X × X) (hl : ∀ x, l x = r x → x = e) :
    (∑ i, Nat.card {x // f i (l x).1 (l x).2 = f i (r x).1 (r x).2}) + 1 ≤
      Fintype.card X + Fintype.card A := by
  classical
  let C (i : A) (x : X) := f i (l x).1 (l x).2 = f i (r x).1 (r x).2
  have ub (x : X) : #(univ.filter (fun i => C i x)) + (if e = x then 1 else 0) ≤
      1 + (if e = x then Fintype.card A else 0) := by
    by_cases hx : e = x
    · simp only [hx,ite_true,add_comm 1]
      exact Nat.add_le_add_right (card_filter_le _ _) _
    simp only [hx,ite_false,add_zero]
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    exact hx (hl x ((h.2 i j hn).1 (Prod.ext (mem_filter.mp hi).2 (mem_filter.mp hj).2))).symm
  have tot := sum_le_sum (s := univ) (fun x _ => ub x)
  rw [sum_add_distrib,sum_add_distrib] at tot
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,smul_eq_mul,mul_one,card_filter] at tot
  rw [sum_comm] at tot
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] using tot

theorem sum_bound (h : Family f) (e : X) {q : ℕ}
    (hc : ∀ i, q ≤ Nat.card {x // f i x e = f i e e} +
      Nat.card {x // f i e x = f i e e} + Nat.card {x // f i x e = f i e x}) :
    Fintype.card A * q + 3 ≤ 3*(Fintype.card X + Fintype.card A) := by
  have one := collision h e (fun x => (x,e)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).1)
  have two := collision h e (fun x => (e,x)) (fun _ => (e,e)) (fun _ he => (Prod.mk.inj he).2)
  have three := collision h e (fun x => (x,e)) (fun x => (e,x)) (fun _ he => (Prod.mk.inj he).1)
  have total := sum_le_sum (s := univ) (fun i _ => hc i)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at total
  dsimp only at one two three
  omega

theorem square_bound {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^2)
    (hs : Fintype.card A * (2*p+1) + 3 ≤ 3*(Fintype.card X + Fintype.card A)) :
    Fintype.card A ≤ 3*(p+1)/2 := by
  rw [hn] at hs
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  by_contra! bad
  have gt := Nat.mul_lt_mul_of_pos_left bad (show 0 < p-1 by have := hp.two_le; omega)
  have hp1 : p-1+1=p := by have := hp.two_le; omega
  nlinarith [congrArg (· * Fintype.card A) hp1, congrArg (· * p) hp1]

theorem upper {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^2) (h : Family f) :
    Fintype.card A ≤ 3*(p+1)/2 := by
  by_cases ha : 1 < Fintype.card A
  · obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by
      rw [hn]; exact pow_pos hp.pos _)
    apply square_bound hp hn
    apply sum_bound h e
    intro i
    exact OrthCost.cost hp (by rw [Nat.card_eq_fintype_card,hn]) (f i) (h.1 i) (balanced h ha i) e
  have := hp.two_le
  omega

/-- Exact maximum for prime-square orders. Labels are unrestricted. -/
theorem maximum {p : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^2) :
    IsGreatest {n : ℕ | ∃ f : Fin n → Op X, Family f} (3*(p+1)/2) := by
  refine ⟨lower hp hn,?_⟩
  rintro n ⟨f,hf⟩
  simpa only [Fintype.card_fin] using upper hp hn hf

theorem distinct {Y B : Type*} [Nontrivial Y] {g : B → Op Y} (h : Family g) : Injective g := by
  intro a b he
  by_contra hn
  have hsur := (h.2 a b hn).2
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Y
  obtain ⟨v,hv⟩ := hsur (x,y)
  rw [he] at hv
  exact hxy ((Prod.mk.inj hv).1.symm.trans (Prod.mk.inj hv).2)

end Orth
