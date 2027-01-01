import SixExact
import SixCov

/-! Rigidity at the sixth-power maximum and a coordinate classification. -/
namespace Orth.Six
open Finset OrthCost

variable {p : ℕ} {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

private theorem budget_rigid (hf : Family f) (hb : ∀ i,Balanced (f i))
    (e : X) (hs : (∑ i,R f e i)+1=Fintype.card X+Fintype.card A) : Rigid f := by
  intro i x y s t hi
  by_cases hxy : x = y
  · rw [hxy]
  have ht (j : A) : R f e j ≤ Nat.card {z // f j z t = f j y t} := by
    unfold R
    rw [Profile.fiber_constant (Assoc.rev_op (hf.1 j)) (hb j).rev_op e t]
    exact fiber_move (Assoc.rev_op (hf.1 j)) (hb j).rev_op t t y
  have eq := le_antisymm
    (collision hf y (fun z => (z,t)) (fun _ => (y,t)) (fun _ he => (Prod.mk.inj he).1))
    (hs ▸ Nat.add_le_add_right (sum_le_sum (s := univ) fun j _ => ht j) 1)
  obtain ⟨j,hj⟩ := covered hf y (fun z => (z,t)) (fun _ => (y,t))
    (fun _ he => (Prod.mk.inj he).1) eq x hxy
  rw [same_row hf hb hxy s t hi hj]
  exact hj

private theorem saturated_C (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hf : Family f) (hb : ∀ i,Balanced (f i)) (hm : Fintype.card A = p^4+p^2+1)
    (e : X) (x : X) :
    (∑ i,C f x i) + 1 = Fintype.card X + Fintype.card A := by
  obtain ⟨_,_,hc,hl⟩ := (bounds hp hn hf hb e).saturated hp hm
  have ha := aggregate hp (Nat.card_eq_fintype_card.trans hn) hf hb e hl
  rw [← hn] at hc
  by_contra ne
  have htot := sum_lt_sum (s := univ) (fun u _ => collision_C hf u)
    ⟨x,mem_univ _,lt_of_le_of_ne (collision_C hf x) ne⟩
  rw [sum_add_distrib,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    ← hc,mul_add] at htot
  exact htot.not_ge (Nat.add_le_add_right ha _)

theorem describe_all (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hf : Family f) (hm : Fintype.card A = p^4+p^2+1) : Described f := by
  have ht : 1 < Fintype.card A := by have := pow_pos hp.pos 2; omega
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; exact pow_pos hp.pos _)
  obtain ⟨e⟩ := ‹Nonempty X›
  have hb := balanced hf ht
  have hs := ((bounds hp hn hf hb e).saturated hp hm).2.1
  rw [← hn] at hs
  exact describe hf (rectangular hf ht (budget_rigid hf hb e hs))

theorem profile (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hf : Family f) (hm : Fintype.card A = p^4+p^2+1) (i : A) (e : X) :
    Nat.card (Fiber (f i) e) = p^2 ∧ Nat.card (Fiber (rev (f i)) e) = p^2 ∧
    Nat.card (Intersection (f i) e) = p^2 ∧ Nat.card (CenterAt (f i) e) = p^2 := by
  have ht : 1 < Fintype.card A := by have := pow_pos hp.pos 2; omega
  have hb := balanced hf ht
  have hd := describe_all hp hn hf hm
  have hall (j : A) : H f e j ≤ C f e j :=
    centers_full hf hb hd (saturated_C hp hn hf hb hm e) j e
  have hu : (∑ j,H f e j)+1 ≤ p^6 + Fintype.card A := by
    rw [← hn]
    exact le_trans (Nat.add_le_add_right (sum_le_sum (fun j _ => hall j)) _) (collision_C hf e)
  obtain ⟨hl,hr,hi⟩ := (bounds hp hn hf hb e).profiles hp hm hu i
  exact ⟨hl,hr,hi,(le_antisymm (Profile.center_le (hf.1 i) (hb i) e) (hall i)).trans hi⟩

theorem classification (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hm : Fintype.card A = p^4+p^2+1) : Family f ↔ Described f :=
  ⟨fun h => describe_all hp hn h hm,Described.family⟩

/-- Prescribe the three coordinate sizes and the abelian group explicitly.
The compatibility test uses differences of coordinates of individual points. -/
theorem explicit_classification (hp : Nat.Prime p) (hn : Fintype.card X = p^6)
    (hm : Fintype.card A = p^4+p^2+1) :
    Family f ↔ ∃ d : A → Chart X, f = (fun i => (d i).op) ∧
      (∀ i, Nat.card (d i).L = p^2 ∧ Nat.card (d i).R = p^2 ∧
        Nat.card (d i).G = p^2 ∧ ∀ x y : (d i).G, x*y=y*x) ∧
      ∀ i j, i ≠ j → Compatible (d i) (d j) := by
  constructor
  · intro hf
    let _ : Fact p.Prime := ⟨hp⟩
    have ht : 1 < Fintype.card A := by have := pow_pos hp.pos 2; omega
    let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; exact pow_pos hp.pos _)
    obtain ⟨e⟩ := ‹Nonempty X›
    have hb := balanced hf ht
    have hs := ((bounds hp hn hf hb e).saturated hp hm).2.1
    rw [← hn] at hs
    have hr := budget_rigid hf hb e hs
    have each (i : A) : ∃ c : Chart X, f i = c.op ∧ Nat.card c.L = p^2 ∧
        Nat.card c.R = p^2 ∧ Nat.card c.G = p^2 ∧ ∀ x y : c.G, x*y=y*x := by
      obtain ⟨u,hu,hmu⟩ := has_identity_cell (hf.1 i) (hb i) (hr i)
      obtain ⟨grp,d,hd⟩ := coordinates (hf.1 i) (hb i) u hu hmu
      obtain ⟨hl,hR,hg,_⟩ := profile hp hn hf hm i u
      have he : Nat.card (Corner (f i) u) = p^2 := (corner_eq (hf.1 i) hu).trans hg
      refine ⟨⟨_,_,_,grp,d⟩,?_,hl,hR,he,?_⟩
      · funext x y
        apply d.injective
        exact (hd x y).trans (d.apply_symm_apply _).symm
      · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq he).is_comm.comm
    choose c hc using each
    refine ⟨c,funext fun i => (hc i).1,fun i => (hc i).2,?_⟩
    intro i j hij
    apply (chart_test _ _).mp
    rw [← (hc i).1,← (hc j).1]
    exact hf.2 i j hij
  · rintro ⟨d,hd,_,hc⟩
    exact Described.family ⟨d,hd,hc⟩

end Orth.Six

