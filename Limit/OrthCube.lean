import Orth
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Ring

/-!
An operation for every projective point of the dual of a cubic field extension.
-/
namespace Orth.Cubic
open Module Function
open scoped Pointwise

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

abbrev Label (F E : Type*) [Field F] [Field E] [Algebra F E] := Projectivization F (E →ₗ[F] F)

theorem line (hd : finrank F E = 3) {a b : Label F E} (hab : a ≠ b)
    {x y : E} (hx : x ≠ 0) (ax : a.rep x = 0) (bx : b.rep x = 0)
    (ay : a.rep y = 0) (by' : b.rep y = 0) : ∃ k : F, k • x = y := by
  have hna := a.rep_ne_zero
  have he : ¬a.rep.ker ≤ b.rep.ker := by
    intro h
    obtain ⟨v,hv⟩ := (LinearMap.surjective_iff_ne_zero.mpr hna) 1
    apply hab
    have he : b.rep v • a.rep = b.rep := by
      ext z
      have hz : z - a.rep z • v ∈ a.rep.ker := by
        rw [LinearMap.mem_ker,map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
      have ht := LinearMap.mem_ker.mp (h hz)
      rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul,mul_comm] at ht
      exact ht.symm
    have eq := (Projectivization.mk_eq_mk_iff' F _ _ b.rep_ne_zero hna).mpr ⟨b.rep v,he⟩
    rw [a.mk_rep,b.mk_rep] at eq
    exact eq.symm
  have lt : a.rep.ker ⊓ b.rep.ker < a.rep.ker :=
    lt_of_le_not_ge inf_le_left (fun c => he (c.trans inf_le_right))
  have ld := Submodule.finrank_lt_finrank_of_lt lt
  have up := Submodule.finrank_lt_finrank_of_lt
    (show a.rep.ker < ⊤ from lt_top_iff_ne_top.mpr (fun h => hna (LinearMap.ker_eq_top.mp h)))
  rw [finrank_top,hd] at up
  have le : F ∙ x ≤ a.rep.ker ⊓ b.rep.ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨ax,bx⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_singleton hx]; omega)
  apply Submodule.mem_span_singleton.mp
  rw [eq]
  exact ⟨ay,by'⟩

theorem generator [Algebra.IsSeparable F E] (hd : finrank F E = 3) :
    ∃ (b : Basis (Fin 3) F E) (w : E), b 0 = 1 ∧ b 1 = w ∧ b 2 = w^2 := by
  let P := Field.powerBasisOfFiniteOfSeparable F E
  have hh : P.dim = 3 := P.finrank.symm.trans hd
  refine ⟨P.basis.reindex (finCongr hh),P.gen,?_,?_,?_⟩
  · rw [Basis.reindex_apply,P.basis_eq_pow]
    exact pow_zero _
  · rw [Basis.reindex_apply,P.basis_eq_pow]
    exact pow_one _
  · rw [Basis.reindex_apply,P.basis_eq_pow]
    rfl

variable {b : Basis (Fin 3) F E} {w : E}
    (b0 : b 0 = 1) (b1 : b 1 = w) (b2 : b 2 = w^2)

omit [FiniteDimensional F E] in
include b0 b1 b2 in
theorem tri (l : Label F E) (x : E) (h : l.rep x = 0)
    (h' : l.rep (w*x) = 0) (h'' : l.rep (w^2*x) = 0) : x = 0 := by
  by_contra hn
  let f := l.rep.comp (LinearMap.mul F E x)
  have hz : f = 0 := by
    apply b.ext
    intro i
    change l.rep (x * b i) = 0
    fin_cases i
    · change l.rep (x * b 0) = 0
      rw [b0,mul_one,h]
    · change l.rep (x * b 1) = 0
      rw [b1,mul_comm x,h']
    · change l.rep (x * b 2) = 0
      rw [b2,mul_comm x,h'']
  apply l.rep_ne_zero
  ext y
  have he := LinearMap.congr_fun hz (x⁻¹ * y)
  change l.rep (x * (x⁻¹ * y)) = 0 at he
  rwa [mul_inv_cancel_left₀ hn] at he

include b0 b1 b2 in
theorem independent (hd : finrank F E = 3) {t u : Label F E} (htu : t ≠ u)
    (x y : E) (a : t.rep x = 0) (a' : u.rep x = 0) (c : t.rep (w*y) = 0)
    (c' : u.rep (w*y) = 0) (d : t.rep (w^2*(x+y)) = 0) (d' : u.rep (w^2*(x+y)) = 0) :
    x = 0 ∧ y = 0 := by
  have hw : w ≠ 0 := b1 ▸ b.ne_zero 1
  by_cases hx : x = 0
  · refine ⟨hx,?_⟩
    by_contra hy
    obtain ⟨r,hr⟩ := line hd htu (mul_ne_zero hw hy) c c' d d'
    rw [hx,zero_add,pow_two,mul_assoc] at hr
    have hh : r • b 0 = b 1 := by
      rw [b0,b1]
      apply mul_right_cancel₀ (mul_ne_zero hw hy)
      rwa [smul_mul_assoc,one_mul]
    have bad := congrArg (b.coord 1) hh
    simp [Basis.coord_apply,Basis.repr_self] at bad
  obtain ⟨r,hr⟩ := line hd htu hx a a' c c'
  obtain ⟨s,hs⟩ := line hd htu hx a a' d d'
  have hh : s • b 0 = b 2 + r • b 1 := by
    rw [b0,b1,b2]
    apply mul_right_cancel₀ hx
    rw [smul_mul_assoc,one_mul,hs,mul_add,add_mul,smul_mul_assoc,← mul_smul_comm,hr]
    ring
  have bad := congrArg (b.coord 2) hh
  simp [Basis.coord_apply,Basis.repr_self] at bad

noncomputable def coords (w : E) (t : Label F E) (x : E) : F × F × F :=
  (t.rep x,t.rep (w*x),t.rep (w^2*x))

variable [Finite E] [Finite F]

omit [FiniteDimensional F E] [Finite E] in
include b0 b1 b2 in
theorem coords_bijective (hc : Nat.card E = Nat.card F ^ 3) (t : Label F E) :
    Bijective (coords w t) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [hc,Nat.card_prod,Nat.card_prod]; ring⟩
  intro x y e
  simp only [coords,Prod.mk.injEq] at e
  apply sub_eq_zero.mp
  exact tri b0 b1 b2 t (x-y) (by rw [map_sub,e.1,sub_self])
    (by rw [mul_sub,map_sub,e.2.1,sub_self]) (by rw [mul_sub,map_sub,e.2.2,sub_self])

include b0 b1 b2 in
theorem cubic_family (hc : Nat.card E = Nat.card F ^ 3) (hd : finrank F E = 3) :
    ∃ f : Label F E → Op E, Family f := by
  let g (t : Label F E) := Equiv.ofBijective (coords w t) (coords_bijective b0 b1 b2 hc t)
  let f (t : Label F E) (x y : E) :=
    (g t).symm (t.rep x,t.rep (w*y),t.rep (w^2*x) + t.rep (w^2*y))
  have eq (t : Label F E) (x y : E) :
      coords w t (f t x y) = (t.rep x,t.rep (w*y),t.rep (w^2*x) + t.rep (w^2*y)) :=
    (g t).apply_symm_apply _
  have e1 (t) (x y : E) := congrArg Prod.fst (eq t x y)
  have e2 (t) (x y : E) := congrArg (fun p : F × F × F => p.2.2) (eq t x y)
  have e3 (t) (x y : E) := congrArg (fun p : F × F × F => p.2.1) (eq t x y)
  dsimp only [coords] at e1 e2 e3
  refine ⟨f,?_,?_⟩
  · intro t x y z
    apply (coords_bijective b0 b1 b2 hc t).1
    rw [eq,eq,e1,e3,e2,e2,add_assoc]
  · intro t u h
    apply Injective.bijective_of_finite
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    obtain ⟨ht,hu⟩ := Prod.mk.inj he
    have ht' := congrArg (coords w t) ht
    have hu' := congrArg (coords w u) hu
    simp only [eq,Prod.mk.injEq] at ht' hu'
    have hdif (l : Label F E) (hl : l.rep (w^2*x) + l.rep (w^2*y) =
        l.rep (w^2*x') + l.rep (w^2*y')) :
        l.rep (w^2*((x-x')+(y-y'))) = 0 := by
      rw [show x-x'+(y-y') = (x+y)-(x'+y') by ring,mul_sub,map_sub,
          mul_add,mul_add,map_add,map_add,hl,sub_self]
    obtain ⟨hx,hy⟩ := independent b0 b1 b2 hd h (x-x') (y-y')
      (by rw [map_sub,ht'.1,sub_self]) (by rw [map_sub,hu'.1,sub_self])
      (by rw [mul_sub,map_sub,ht'.2.1,sub_self]) (by rw [mul_sub,map_sub,hu'.2.1,sub_self])
      (hdif t ht'.2.2) (hdif u hu'.2.2)
    exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

omit [Finite E] in
theorem labels (hd : finrank F E = 3) :
    Nat.card (Label F E) = Nat.card F ^ 2 + Nat.card F + 1 := by
  have he : finrank F (E →ₗ[F] F) = 3 := by
    rw [Module.finrank_linearMap,hd,Module.finrank_self,mul_one]
  rw [Projectivization.card_of_finrank F _ he]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
  omega

theorem lower {X : Type*} [Fintype X] {p : ℕ} (hp : Nat.Prime p)
    (hn : Fintype.card X = p^3) :
    ∃ f : Fin (p^2+p+1) → Op X, Family f := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F' := ZMod p
  let E' := GaloisField p 3
  have hd : finrank F' E' = 3 := GaloisField.finrank p (by decide)
  have hf : Nat.card F' = p := by rw [Nat.card_eq_fintype_card]; exact ZMod.card p
  have he : Nat.card E' = p^3 := GaloisField.card p 3 (by decide)
  obtain ⟨b,w,b0,b1,b2⟩ := generator hd
  obtain ⟨f,hf'⟩ := cubic_family b0 b1 b2 (he.trans (congrArg (· ^ 3) hf.symm)) hd
  have hl : Nat.card (Label F' E') = p^2+p+1 := by rw [labels hd,hf]
  let _ : Finite (Label F' E') := (Nat.card_pos_iff.mp (by rw [hl]; omega)).2
  let i := (Finite.equivFinOfCardEq hl).symm
  let j := (Finite.equivFinOfCardEq (show Nat.card X = p^3 by
    rw [Nat.card_eq_fintype_card,hn])).trans (Finite.equivFinOfCardEq he).symm
  exact Orth.transport i j hf'

end Orth.Cubic
