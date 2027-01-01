import RowFrame
import Incidence
import Uniform
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Turn the matrix data and a cleared selection into a family on any
carrier of the right size. -/
namespace Orth.Asy
open Module Matrix
noncomputable section
variable {F : Type} [Field F] [NeZero (2:F)] (g : Data F)

def frame (i : Fin 3) {x : M F} (hx : IsUnit x) : Frame F (M F) where
  T := T g i x
  B := x
  C := g.K i*x
  free := by
    intro u v h
    let P := R (g.A (i+1))
    have hn : P x x ≠ 0 := (det_eval _ x (g.tr _)).symm ▸
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hx))
    have hk : P (g.K i*x) (g.K i*x) ≠ 0 := (det_eval _ _ (g.tr _)).symm ▸
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp ((g.unitK i).mul hx)))
    have ht : P (g.K i*x) x = 0 := cross_eval _ _ _ (g.zeroR i)
    have h₁ : P x (u • x + v • (g.K i*x)) = 0 := h.1
    have h₂ : P (g.K i*x) (u • x + v • (g.K i*x)) = 0 := h.2
    simp only [map_add,map_smul,smul_eq_mul,ht,mul_zero,zero_add] at h₁ h₂
    have hv := (mul_eq_zero.mp h₂).resolve_right hk
    rw [hv,zero_mul,add_zero] at h₁
    exact ⟨(mul_eq_zero.mp h₁).resolve_right hn,hv⟩
  spans := by
    intro z
    let P := R (g.A (i+1))
    let y := g.K i*x
    have hn : P x x ≠ 0 := by
      unfold P
      rw [det_eval _ _ (g.tr _)]
      exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hx)
    have hk : P y y ≠ 0 := by
      unfold P
      rw [det_eval _ _ (g.tr _)]
      exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp ((g.unitK i).mul hx))
    have ht : P y x = 0 := cross_eval _ _ _ (g.zeroR i)
    let v := P y z / P y y
    let u := (P x z - v * P x y) / P x x
    refine ⟨u,v,?_,?_⟩
    · change P x (z-(u • x + v • y)) = 0
      simp only [map_sub,map_add,map_smul,smul_eq_mul,u,div_mul_cancel₀ _ hn,sub_add_cancel,sub_self]
    · change P y (z-(u • x + v • y)) = 0
      simp only [map_sub,map_add,map_smul,smul_eq_mul,ht,mul_zero,zero_add,v,
        div_mul_cancel₀ _ hk,sub_self]

variable {k : ℕ} (o : Options g k)

def Fr (a : Label F) (s : Fin k) := frame g a.1 ((o a).unit s)

theorem Fr_T (a : Label F) (s : Fin k) :
    (Fr g o a s).T = T g a.1 (base a.2) := T_eq g _ ((o a).unit s).ne_zero ((o a).mem s)

variable [Fintype F]

theorem common_slot (i : Fin 3) (a b : Idx F) (hne : a ≠ b) (s t : Fin k) :
    Pair ((Fr g o (i,a) s).op i) ((Fr g o (i,b) t).op i) := by
  apply Frame.aligned
  · rw [Fr_T,Fr_T]
    exact Submodule.disjoint_def.mp (T_skew g i hne)
  · intro u v l r he
    apply Submodule.disjoint_def.mp (base_skew (g.disc i) hne)
    · exact D_sub ((o (i,a)).mem s) ⟨u,v,rfl⟩
    · rw [he]
      exact D_sub ((o (i,b)).mem t) ⟨l,r,rfl⟩

theorem next_slot (i : Fin 3) (a b : Idx F) (s t : Fin k)
    (hl : ¬Direct g o (i+1,b) t a) (hr : ¬Reverse g o (i,a) s b) :
    Pair ((Fr g o (i,a) s).op i) ((Fr g o (i+1,b) t).op (i+1)) := by
  let A := g.A (i+1)
  let x := (o (i,a)).point s
  let y := (o (i+1,b)).point t
  apply Frame.mixed _ _ _ (R A)
  · exact fun _ => Iff.rfl
  · exact fun z => TK g (i+1) y z
  · exact cross_eval _ _ _ (g.zeroR i)
  · exact cross_eval _ _ _ (g.zeroL (i+1))
  · change IsSquare (R (g.A (i+1)) x x)
    rw [det_eval _ _ (g.tr _)]
    exact (o (i,a)).sign s
  · change R (g.A (i+1)) x x ≠ 0
    rw [det_eval _ _ (g.tr _)]
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp ((o (i,a)).unit s))
  · change ¬IsSquare (R (g.A (i+1)) (g.K (i+1)*y) (g.K (i+1)*y))
    rw [det_eval _ _ (g.tr _),det_mul]
    intro he
    have h := he.div ((o (i+1,b)).sign t)
    have hn : y.det ≠ 0 := isUnit_iff_ne_zero.mp
      ((isUnit_iff_isUnit_det _).mp ((o (i+1,b)).unit t))
    exact g.sign _ (by change IsSquare (_*y.det / y.det) at h; rwa [mul_div_cancel_right₀ _ hn] at h)
  · rw [Fr_T]
    unfold Direct at hl
    simp only [show i+1+2=i from (show ∀ j : Fin 3, j+1+2=j by decide) i] at hl
    exact hl
  · rw [Fr_T]
    exact hr


theorem assemble {S : Finset (Label F)} {f : Label F → Fin k} (hc : Clear g o S f) :
    Family (fun a : S => (Fr g o a.val (f a.val)).op a.val.1) := by
  refine ⟨fun _ => Frame.assoc _ _,?_⟩
  rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ h
  have cases : i = j ∨ j = i+1 ∨ i = j+1 := by
    exact (show ∀ i j : Fin 3, i=j ∨ j=i+1 ∨ i=j+1 by decide) i j
  rcases cases with rfl|rfl|rfl
  · exact common_slot g o _ a b (fun he => h (Subtype.ext (Prod.ext rfl he))) _ _
  · obtain ⟨hl,hr⟩ := hc _ ha _ hb rfl
    exact next_slot g o i a b _ _ hl hr
  · obtain ⟨hl,hr⟩ := hc _ hb _ ha rfl
    exact (next_slot g o j b a _ _ hl hr).symm

theorem export_clear {X : Type*} [Fintype X] (hn : Fintype.card X = Fintype.card F ^ 4)
    {S : Finset (Label F)} {f : Label F → Fin k} (hc : Clear g o S f) :
    ∃ U : Set (Op X), allowable U ∧ U.ncard = S.card := by
  classical
  let _ : Finite (Dual F (M F)) := Finite.of_injective
    (fun l : Dual F (M F) => (l : M F → F)) (fun _ _ h => LinearMap.ext (congrFun h))
  let _ := Fintype.ofFinite (Dual F (M F))
  have hh : Fintype.card X = Fintype.card (Dual F (M F)) := by
    rw [hn,Module.card_eq_pow_finrank (K := F) (V := Dual F (M F)),
      Subspace.dual_finrank_eq,Module.finrank_matrix]
    simp
  let _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [hn]; exact one_lt_pow₀ Fintype.one_lt_card (by decide))
  obtain ⟨l,hl⟩ := transport (Equiv.refl _) (Fintype.equivOfCardEq hh) (assemble g o hc)
  refine ⟨Set.range l,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hl.1 a
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
    exact hl.2 a b (fun hab => he (congrArg l hab))
  rw [Set.ncard_range_of_injective (distinct hl),Nat.card_eq_fintype_card,Fintype.card_coe]

end
end Orth.Asy

