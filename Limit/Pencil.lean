import MatBase
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Two-dimensional subspaces of 2-by-2 matrices arising from irreducible pencils. -/
namespace Orth.Asy
open Matrix Module
variable {F : Type} [Field F] {K x y : M F}

def Irr (K : M F) := ¬ IsSquare (K.trace ^ 2 - 4 * K.det)

def pencil (K : M F) (a b : F) := a • (1 : M F) + b • K

theorem pencil_det (K : M F) (a b : F) :
    (pencil K a b).det = a^2 + a*b*K.trace + b^2*K.det := by
  simp [pencil,det_fin_two,trace_fin_two]
  ring

theorem pencil_unit (h : Irr K) {a b : F} (hne : a ≠ 0 ∨ b ≠ 0) :
    IsUnit (pencil K a b) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,pencil_det]
  intro he
  by_cases hb : b = 0
  · simp [hb,hne.resolve_right (not_not.mpr hb)] at he
  apply h
  rw [isSquare_iff_exists_sq]
  refine ⟨(2*a+b*K.trace)/b,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero _ hb)]
  linear_combination -4*he

theorem cayley (K : M F) : K*K = K.trace • K - K.det • (1 : M F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,det_fin_two] <;> ring

theorem adj_form (K : M F) : adjugate K = K.trace • (1 : M F) - K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two,adjugate_fin_two]

def D (K x : M F) : Submodule F (M F) where
  carrier := {z | ∃ a b : F, z = a • x + b • (K*x)}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by rw [add_smul,add_smul,add_add_add_comm]⟩
  smul_mem' := by
    rintro t _ ⟨a,b,rfl⟩
    exact ⟨t*a,t*b,by rw [smul_add,mul_smul,mul_smul]⟩

theorem memD (K x : M F) : x ∈ D K x := ⟨1,0,by simp⟩

theorem K_mem (K x : M F) : K*x ∈ D K x := ⟨0,1,by simp⟩

theorem stable {z : M F} (hz : z ∈ D K x) : K*z ∈ D K x := by
  obtain ⟨a,b,rfl⟩ := hz
  rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,← mul_assoc,cayley,sub_mul,
    Matrix.smul_mul,Matrix.smul_mul,one_mul]
  exact (D K x).add_mem ((D K x).smul_mem _ (K_mem K x))
    ((D K x).smul_mem _ ((D K x).sub_mem ((D K x).smul_mem _ (K_mem K x))
      ((D K x).smul_mem _ (memD K x))))

theorem D_sub (hy : y ∈ D K x) : D K y ≤ D K x := by
  rintro z ⟨a,b,rfl⟩
  exact (D K x).add_mem ((D K x).smul_mem _ hy) ((D K x).smul_mem _ (stable hy))

theorem unit_of_mem (h : Irr K) (hx : IsUnit x) (hy : y ∈ D K x) (hne : y ≠ 0) :
    IsUnit y := by
  obtain ⟨a,b,rfl⟩ := hy
  have ht : a ≠ 0 ∨ b ≠ 0 := by by_contra! he; simp [he] at hne
  simpa [pencil,add_mul,Matrix.smul_mul] using (pencil_unit h ht).mul hx

theorem indep (h : Irr K) (hx : x ≠ 0) {a b : F}
    (he : a • x + b • (K*x) = 0) : a = 0 ∧ b = 0 := by
  by_contra! bad
  have ht : a ≠ 0 ∨ b ≠ 0 := by tauto
  have hz := (pencil_unit h ht).mul_left_cancel (b := x) (c := 0)
  exact hx (hz (by simpa [pencil,add_mul,Matrix.smul_mul] using he))

theorem dimD (h : Irr K) (hx : x ≠ 0) : finrank F (D K x) = 2 := by
  let f : F × F →ₗ[F] M F :=
    { toFun := fun a => a.1 • x + a.2 • (K*x)
      map_add' := by intros; simp [add_smul,add_add_add_comm]
      map_smul' := by intros; simp [smul_add,mul_smul] }
  have hi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot.mp _)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact Prod.ext (indep h hx hv).1 (indep h hx hv).2
  have hr : f.range = D K x := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.1,v.2,rfl⟩
    · rintro ⟨a,b,rfl⟩
      exact ⟨(a,b),rfl⟩
  rw [← hr,LinearMap.finrank_range_of_inj hi,finrank_prod,finrank_self]

theorem D_eq (h : Irr K) (hy : y ∈ D K x) (hne : y ≠ 0) : D K y = D K x := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨a,b,rfl⟩ := hy
    simp at hne
  exact Submodule.eq_of_le_of_finrank_le (D_sub hy) (by rw [dimD h hne,dimD h hx])


theorem D_disjoint (h : Irr K) (hxy : y ∉ D K x) : Disjoint (D K x) (D K y) := by
  rw [Submodule.disjoint_def]
  intro z h₁ h₂
  by_contra hz
  exact hxy (by rw [← D_eq h h₁ hz,D_eq h h₂ hz]; exact memD _ _)

theorem D_top (h : Irr K) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : Disjoint (D K x) (D K y)) :
    D K x ⊔ D K y = ⊤ := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (D K x) (D K y)
  rw [hxy.eq_bot,dimD h hx,dimD h hy] at he
  apply Submodule.eq_top_of_finrank_eq
  simpa [Module.finrank_matrix] using he

abbrev Idx (F : Type) [Field F] := F × Fˣ
def base (i : Idx F) : M F := !![1,i.1; 0,↑i.2]

theorem base_unit (i : Idx F) : IsUnit (base i) := by
  rw [isUnit_iff_isUnit_det]
  simp [base,det_fin_two]

theorem base_skew (h : Irr K) {i j : Idx F} (hne : i ≠ j) :
    Disjoint (D K (base i)) (D K (base j)) := by
  have h10 : K 1 0 ≠ 0 := by
    intro he
    apply h
    rw [isSquare_iff_exists_sq]
    refine ⟨K 0 0 - K 1 1,?_⟩
    rw [trace_fin_two,det_fin_two,he]
    ring
  apply D_disjoint h
  rintro ⟨a,b,he⟩
  have hb : b = 0 := by
    have hb := congrArg (fun z : M F => z 1 0) he
    simpa [base,Matrix.mul_apply,Fin.sum_univ_two,h10] using hb.symm
  rw [hb,zero_smul,add_zero] at he
  have ha : a = 1 := by
    simpa [base] using (congrArg (fun z : M F => z 0 0) he).symm
  rw [ha,one_smul] at he
  apply hne
  exact Prod.ext (congrArg (fun z : M F => z 0 1) he.symm)
    (Units.ext (congrArg (fun z : M F => z 1 1) he.symm))

theorem ID {g : Data F} (i : Fin 3) : Irr (g.K i) := g.disc i

theorem Data.unitA (g : Data F) (i : Fin 3) : IsUnit (g.A i) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (g.inv i))

theorem Data.unitK (g : Data F) (i : Fin 3) : IsUnit (g.K i) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun he => (g.sign i) (he.symm ▸ IsSquare.zero)))

end Orth.Asy

