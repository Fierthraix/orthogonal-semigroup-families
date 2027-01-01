import OrthCube
import OrthCubeUpper
import OrthTight
import OrthPrime

namespace Orth
open Function

variable {p : ℕ} {X A : Type*} [Fintype X] [Fintype A] {f : A → Op X}

/-- Complete numerical answer at all prime cubes. -/
theorem cube_maximum (hp : Nat.Prime p) (hn : Fintype.card X = p^3) :
    IsGreatest {n : ℕ | ∃ f : Fin n → Op X, Family f} (p^2+p+1) := by
  refine ⟨Cubic.lower hp hn,?_⟩
  rintro n ⟨f,hf⟩
  simpa only [Fintype.card_fin] using cube_upper hp hn hf

theorem cube_extremal (hp : Nat.Prime p) (hn : Fintype.card X = p^3)
    (h : Family f) (hm : Fintype.card A = p^2+p+1) :
    Tight f (3*p) ∧ Rigid f := by
  have hb : ∀ i, OrthCost.Balanced (f i) := balanced h (by have := hp.pos; omega)
  have hc (i : A) (e : X) : 3*p ≤ cost (f i) e :=
    OrthCost.cube_cost hp (by rw [Nat.card_eq_fintype_card,hn]) (h.1 i) (hb i) e
  have hs : Fintype.card A * (3*p) + 3 = 3*(Fintype.card X + Fintype.card A) := by
    rw [hm,hn]; ring
  exact ⟨tight h hc hs,rigid h hb hc hs⟩

theorem square_extremal (hp : Nat.Prime p) (ho : Odd p) (hn : Fintype.card X = p^2)
    (h : Family f) (hm : Fintype.card A = 3*(p+1)/2) :
    Tight f (2*p+1) ∧ Rigid f := by
  have hb : ∀ i, OrthCost.Balanced (f i) := balanced h (by have := hp.two_le; omega)
  have hc (i : A) (e : X) : 2*p+1 ≤ cost (f i) e :=
    OrthCost.cost hp (by rw [Nat.card_eq_fintype_card,hn]) (f i) (h.1 i) (hb i) e
  have hs : Fintype.card A * (2*p+1) + 3 = 3*(Fintype.card X + Fintype.card A) := by
    obtain ⟨k,hk⟩ := ho
    rw [hn,hk,show Fintype.card A = 3*(k+1) by omega]
    ring
  exact ⟨tight h hc hs,rigid h hb hc hs⟩

end Orth
