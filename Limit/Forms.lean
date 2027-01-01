import Pencil

/-! The two faces of each polar plane, and separation across different systems. -/
namespace Orth.Asy
open Matrix Module
variable {F : Type} [Field F] {K A B x y : M F}

def beta : M F →ₗ[F] M F →ₗ[F] F :=
  let f (x y : M F) := (x 0 0*y 1 1 - x 0 1*y 1 0 - x 1 0*y 0 1 + x 1 1*y 0 0) / 2
  { toFun := fun x =>
      { toFun := f x
        map_add' := by intros; simp [f]; ring
        map_smul' := by intros; simp [f]; ring }
    map_add' := by intros; ext; simp [f]; ring
    map_smul' := by intros; ext; simp [f]; ring }

theorem beta_eval (x y : M F) :
    beta x y = (x 0 0*y 1 1 - x 0 1*y 1 0 - x 1 0*y 0 1 + x 1 1*y 0 0) / 2 := rfl

theorem beta_trace (x y : M F) : beta x y = (x.adjugate * y).trace / 2 := by
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [beta_eval,adjugate_fin_two]
  ring

theorem beta_sym (x y : M F) : beta x y = beta y x := by
  rw [beta_eval,beta_eval]; ring

theorem beta_adj (A x y : M F) : beta (A*x) y = beta x (A.adjugate*y) := by
  rw [beta_trace,beta_trace,adjugate_mul_distrib,mul_assoc]

def R (A : M F) : M F →ₗ[F] M F →ₗ[F] F :=
  { toFun := fun x => beta (A*x)
    map_add' := by intros; rw [mul_add,map_add]
    map_smul' := by intros; rw [Matrix.mul_smul,map_smul]; rfl }

theorem R_eval (A x y : M F) : R A x y = beta (A*x) y := rfl

theorem self_eval (A x : M F) : R A x x = A.trace*x.det / 2 := by
  simp only [R_eval,beta_eval,trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem cross_eval (A K x : M F) (h : (A*K).trace = 0) : R A (K*x) x = 0 := by
  change beta (A*(K*x)) x = 0
  rw [← mul_assoc,← R_eval,self_eval,h,zero_mul,zero_div]

theorem det_eval [NeZero (2 : F)] (A x : M F) (h : A.trace = 2) :
    R A x x = x.det := by rw [self_eval,h,mul_div_cancel_left₀ _ two_ne_zero]

theorem beta_sep [NeZero (2 : F)] {x : M F} (h : ∀ y, beta y x = 0) : x = 0 := by
  have ha := h !![0,0; 0,1]
  have hb := h !![0,0; 1,0]
  have hc := h !![0,1; 0,0]
  have hd := h !![1,0; 0,0]
  simp [beta_eval,div_eq_zero_iff,two_ne_zero] at ha hb hc hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hd]

theorem vanish_D {L : M F →ₗ[F] F} (h₁ : L x = 0) (h₂ : L (K*x) = 0)
    {y : M F} (hy : y ∈ D K x) : L y = 0 := by
  obtain ⟨a,b,rfl⟩ := hy
  rw [map_add,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,add_zero]

def T (g : Data F) (i : Fin 3) (x : M F) :=
  (R (g.A (i+1)) x).ker ⊓ (R (g.A (i+1)) (g.K i*x)).ker

theorem T_iff (g : Data F) (i : Fin 3) (x y : M F) :
    y ∈ T g i x ↔ ∀ z ∈ D (g.K i) x, R (g.A (i+1)) z y = 0 :=
  ⟨fun h _ hz => vanish_D (L := (R (g.A (i+1))).flip y) h.1 h.2 hz,
   fun h => ⟨h _ (memD _ _),h _ (K_mem _ _)⟩⟩


theorem T_reverse (g : Data F) (i : Fin 3) (x y : M F) :
    y ∈ T g i x ↔ ∀ z ∈ D (g.K i) x, R (g.A i) y z = 0 := by
  rw [T_iff]
  have flip (z : M F) : R (g.A i) y z = beta ((g.A i).adjugate*z) y := by
    rw [R_eval,beta_adj,beta_sym]
  have h : g.A i * g.A (i+1) = g.K i + 1 := by rw [g.rel,sub_add_cancel]
  constructor
  · intro hy z hz
    have hf : (g.A i * g.A (i+1)).adjugate * z ∈ D (g.K i) x := by
      rw [adj_form,sub_mul,Matrix.smul_mul,one_mul,h,add_mul,one_mul]
      exact (D (g.K i) x).sub_mem ((D (g.K i) x).smul_mem (g.K i + 1).trace hz) ((D _ _).add_mem (stable hz) hz)
    have he := hy _ hf
    rw [R_eval,adjugate_mul_distrib,← mul_assoc,← mul_assoc,mul_adjugate,
      Matrix.smul_mul,one_mul,Matrix.smul_mul,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
    rw [flip]
    exact (mul_eq_zero.mp he).resolve_left (g.inv _)
  · intro hy z hz
    have hf : g.A i * g.A (i+1)*z ∈ D (g.K i) x := by
      rw [h,add_mul,one_mul]
      exact (D _ _).add_mem (stable hz) hz
    have he := hy _ hf
    rw [flip,← mul_assoc,← mul_assoc,adjugate_mul,Matrix.smul_mul,one_mul,
      Matrix.smul_mul,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (g.inv _)

theorem TK (g : Data F) (i : Fin 3) (x y : M F) :
    y ∈ T g i x ↔ R (g.A i) y x = 0 ∧ R (g.A i) y (g.K i*x) = 0 := by
  rw [T_reverse]
  exact ⟨fun h => ⟨h _ (memD _ _),h _ (K_mem _ _)⟩,fun h _ hz => vanish_D h.1 h.2 hz⟩

theorem T_eq (g : Data F) (i : Fin 3) (hx : x ≠ 0) (hy : x ∈ D (g.K i) y) :
    T g i x = T g i y := by
  ext z
  rw [T_iff,T_iff,D_eq (g.disc i) hy hx]

theorem all_forms (L : M F →ₗ[F] F) (h : Irr K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : Disjoint (D K x) (D K y)) (a : ∀ u ∈ D K x, L u = 0)
    (b : ∀ u ∈ D K y, L u = 0) (z : M F) : L z = 0 := by
  have hz : z ∈ D K x ⊔ D K y := by rw [D_top h hx hy hxy]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,a u hu,b v hv,add_zero]

variable [NeZero (2 : F)]

theorem T_skew (g : Data F) (i : Fin 3) {a b : Idx F} (hab : a ≠ b) :
    Disjoint (T g i (base a)) (T g i (base b)) := by
  rw [Submodule.disjoint_def]
  intro z hz hz'
  obtain ⟨w,hw⟩ := (g.unitA (i+1)).exists_right_inv
  apply beta_sep
  intro t
  have h := all_forms ((R (g.A (i+1))).flip z) (g.disc i)
    (base_unit a).ne_zero (base_unit b).ne_zero (base_skew (g.disc i) hab)
    ((T_iff g i _ _).mp hz) ((T_iff g i _ _).mp hz') (w*t)
  change beta (g.A (i+1)*(w*t)) z = 0 at h
  rwa [← mul_assoc,hw,one_mul] at h


/-- Adjacent pencils cannot be totally orthogonal. For A = A(i+1), J = K(i+1),
the J-planes through A*x and A*K(i)*x fill the matrix space. -/
theorem crosses (g : Data F) (i : Fin 3) (hx : IsUnit x) (hy : y ≠ 0)
    (h : ∀ u ∈ D (g.K i) x, ∀ v ∈ D (g.K (i+1)) y, R (g.A (i+1)) u v = 0) : False := by
  let J := g.K (i+1)
  let P := g.A (i+1)
  have h₁ : IsUnit (P*x) := (g.unitA _).mul hx
  have h₂ : IsUnit (P*(g.K i*x)) := (g.unitA _).mul ((g.unitK _).mul hx)
  have h₃ : P*(g.K i*x) ∉ D J (P*x) := by
    rintro ⟨a,b,he⟩
    have hu := g.independent (i+1) (a+1) b
    rw [show i+1+2=i by exact (show ∀ i : Fin 3, i+1+2=i by decide) i] at hu
    apply hu
    apply h₁.mul_right_cancel
    rw [g.rel i,sub_mul,one_mul,mul_sub] at he
    rw [mul_assoc,add_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,add_smul,one_smul]
    rw [← mul_assoc (g.A i),show g.A (i+1) = P from rfl]
    change P * (g.A i * P * x) = _ 
    rw [sub_eq_iff_eq_add.mp he]
    unfold J
    abel
  have vanish (u) (hu : u ∈ D (g.K i) x) : ∀ t ∈ D J (P*u), beta t y = 0 := by
    have hz : J.adjugate*y ∈ D J y := by
      rw [adj_form,sub_mul,Matrix.smul_mul,one_mul]
      exact (D J y).sub_mem ((D J y).smul_mem _ (memD J y)) (K_mem J y)
    have he : beta (J*(P*u)) y = 0 := (beta_adj _ _ _).trans (h u hu _ hz)
    exact fun _ ht => vanish_D (L := beta.flip y) (h u hu _ (memD _ _)) he ht
  exact hy (beta_sep (all_forms (beta.flip y) (g.disc (i+1)) h₁.ne_zero h₂.ne_zero
    (D_disjoint (g.disc _) h₃) (vanish _ (memD _ _)) (vanish _ (K_mem _ _))))

end Orth.Asy

