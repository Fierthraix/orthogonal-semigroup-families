import OrthTriple
import OrthDiv

/-! Balanced associative operations, Rees coordinates and extension to triples. -/
namespace Orth
open Function OrthCost

universe u
variable {X : Type u} [Fintype X] {m : Op X}

theorem cell_idem [Nonempty X] (a : Assoc m) (b : Balanced m) : ∃ e, m e e = e := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,hy⟩ := self_mem a.rev_op b.rev_op x
  change m y x = x at hy
  have hfix : y ∈ Row m x := by
    have hxy : x ∈ Row m y := ⟨x,hy⟩
    rw [row_eq a b hxy]
    exact self_mem a b _
  obtain ⟨z,hz⟩ := hfix
  refine ⟨y,?_⟩
  conv => lhs; rhs; rw [← hz]
  rw [← a,hy,hz]

theorem reassemble (a : Assoc m) (b : Balanced m) {e : X} (he : m e e = e)
    (x t : X) (ht : t ∈ Row m x) (ht' : m e t = m e e) : m t (m e x) = x := by
  exact cancel a b e x (next_in a b ht _) (self_mem a b x)
    (by rw [← a,ht',he,← a,he])

theorem full_coordinates (a : Assoc m) (b : Balanced m) (e : X) (he : m e e = e) :
    ∃ _ : Group (Corner m e), ∃ (d : X ≃ Fiber m e × Corner m e × Fiber (rev m) e)
      (P : Fiber (rev m) e → Fiber m e → Corner m e),
      ∀ x y, d (m x y) = Rees.mul P (d x) (d y) := by
  obtain ⟨grp,_,hgrp⟩ := corner_group a b e he
  obtain ⟨i,hi,hi'⟩ := first_coord a b e
  obtain ⟨j,hj,hj'⟩ := first_coord a.rev_op b.rev_op e
  let g (x : X) : Corner m e := ⟨m (m e x) e,by rw [← a,← a,he],by rw [a _ e e,he]⟩
  let P (u : Fiber (rev m) e) (v : Fiber m e) := g (m u.val v.val)
  have hleft (x) : m (m x e) (j x).val = x :=
    reassemble a.rev_op b.rev_op he x _ (hj x) (j x).property
  have hright (x) : m (i x).val (m e x) = x := reassemble a b he x _ (hi x) (i x).property
  have rebuild (x) : m (m (i x).val (g x).val) (j x).val = x := by
    change m (m _ (m (m e x) e)) _ = x
    rw [← a,hright,hleft]
  let d (x : X) := (i x,g x,j x)
  have hd : Bijective d := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro x y eq
      change (i x,g x,j x) = (i y,g y,j y) at eq
      simp only [Prod.mk.injEq] at eq
      exact (rebuild x).symm.trans (by rw [eq.1,eq.2.1,eq.2.2,rebuild])
    · rw [Nat.card_prod,Nat.card_prod,corner_eq a he,mul_comm (Nat.card (Intersection m e)),
        ← mul_assoc,triple_factor a b e]
  refine ⟨grp,Equiv.ofBijective d hd,P,?_⟩
  intro x y
  refine Prod.ext (hi' x y) (Prod.ext ?_ (hj' y x))
  change g (m x y) = g x * P (j x) (i y) * g y
  apply Subtype.ext
  rw [hgrp,hgrp]
  dsimp only [P,g]
  calc
    _ = m (m e (m (m (m x e) (j x).val) (m (i y).val (m e y)))) e := by rw [hleft,hright]
    _ = _ := by
      have ee (t) : m e (m e t) = m e t := by rw [← a,he]
      simp only [a _ _ _,ee]

theorem extend_triple (a : Assoc m) (b : Balanced m) :
    ∃ f : Fin 3 → Op X, Family f ∧ f 0 = m := by
  by_cases h : Nonempty X
  · obtain ⟨e,he⟩ := cell_idem a b
    obtain ⟨grp,d,P,hP⟩ := full_coordinates a b e he
    obtain ⟨f,hf,h0⟩ := Triple.contains_rees P
    refine ⟨fun i x y => d.symm (f i (d x) (d y)), ⟨?_,?_⟩,?_⟩
    · intro i x y z
      simp only [Equiv.apply_symm_apply,hf.1]
    · intro i j ne
      exact (Equiv.prodCongr d.symm d.symm).bijective.comp
        ((hf.2 _ _ ne).comp (Equiv.prodCongr d d).bijective)
    · funext x y
      change d.symm (f 0 (d x) (d y)) = m x y
      rw [h0,← hP,d.symm_apply_apply]
  · exact ⟨fun _ => m,⟨fun _ => a, fun _ _ _ =>
      ⟨fun x => (h ⟨x.1⟩).elim,fun x => (h ⟨x.1⟩).elim⟩⟩,rfl⟩

theorem triple_iff : (∃ f : Fin 3 → Op X, Family f ∧ f 0 = m) ↔ Assoc m ∧ Balanced m := by
  refine ⟨?_,fun h => extend_triple h.1 h.2⟩
  rintro ⟨f,h,rfl⟩
  exact ⟨h.1 0,(h.2 0 1 (by decide)).balanced⟩

end Orth

