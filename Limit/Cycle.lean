import Forms
import AsymMatrixData
import AsymHeavy

/-! Closed triples of heavy planes and exclusion of a label's own triple. -/
namespace Orth.Asy
open Matrix

variable {F : Type} [Field F] {X W : M F}

/-- The first column determines a matrix commuting with an irreducible pencil. -/
theorem commute_mem (h : Irr W) (c : Commute X W) (x : M F) :
    X * x ∈ D W x := by
  have hn : W 1 0 ≠ 0 := by
    intro he
    apply h
    refine ⟨W 0 0 - W 1 1, ?_⟩
    rw [trace_fin_two,det_fin_two,he]
    ring
  have a := congrArg (fun Y : M F => Y 0 0) c.eq
  have b := congrArg (fun Y : M F => Y 1 0) c.eq
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a b
  have aux : W 1 0 • X =
      (W 1 0 * X 0 0 - X 1 0 * W 0 0) • (1 : M F) + X 1 0 • W := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination a
    · ring
    · linear_combination b
  have hm : W 1 0 • (X * x) ∈ D W x := by
    rw [← Matrix.smul_mul, aux, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
    exact ⟨_, _, rfl⟩
  simpa only [inv_smul_smul₀ hn] using (D W x).smul_mem (W 1 0)⁻¹ hm

variable (g : Data F) {t : F} (gt : TripleMatrix.Good t g.A)

private theorem c_three (i : Fin 3) : i+2+1 = i := by decide +revert
private theorem c_other (i : Fin 3) : i+1+2 = i := by decide +revert
private theorem c_two (i : Fin 3) : i+1+1 = i+2 := by decide +revert

include gt in
/-- Three consecutive transports stay in the starting pencil. -/
theorem cycle_mem (i : Fin 3) (x : M F) :
    g.K (i+1) * (g.K (i+2) * (g.K i * x)) ∈ D (g.A i * g.A (i+2)) x := by
  have hw := heavy_irr g (i+2)
  rw [c_three] at hw
  simpa only [Matrix.mul_assoc] using commute_mem hw (gt.cycle i) x

variable [NeZero (2 : F)]

include gt in
/-- No unit point of a candidate pencil belongs to the transported heavy plane.
The witness for the failed orthogonality is Kᵢ applied to that same point. -/
theorem no_self_point (i : Fin 3) {x y v : M F} (hy : IsUnit y)
    (hd : y ∈ D (g.K i) x) (hv : v ∈ T g i x) : g.K (i+1) * v ≠ y := by
  intro he
  have ha := gt.ka (i+1)
  rw [c_other, ← g.rel] at ha
  have htr : (g.K (i+1) * g.A (i+1) * g.K i).trace = (g.K i).det := by
    rw [ha, Matrix.smul_mul, sub_mul, one_mul, trace_smul, trace_sub, g.zeroL,
      sub_zero, smul_eq_mul, g.rel i, gt.trK, gt.detK, mul_comm]
  have hh : beta (g.A (i+1) * (g.K i * y)) v = 0 :=
    (T_iff g i x v).mp hv _ (stable hd)
  have hz : beta (g.K (i+1) * (g.A (i+1) * (g.K i * y))) y = 0 := by
    conv_lhs => arg 2; rw [← he]
    rw [beta_adj, ← Matrix.mul_assoc (g.K (i+1)).adjugate, adjugate_mul, Matrix.smul_mul, one_mul,
      map_smul, hh, smul_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← R_eval, self_eval, htr] at hz
  exact div_ne_zero (mul_ne_zero
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (g.unitK i)))
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hy))) two_ne_zero hz

/-- A nonzero base suffices to rule out the whole ambient space. -/
theorem T_nonzero_as_D (j : Fin 3) {z w : M F} (hz : z ≠ 0)
    (hw : w ∈ T g j z) (hn : w ≠ 0) : T g j z = D (g.A (j+1) * g.A j) w := by
  have sub {u : M F} (hu : u ∈ T g j z) : D (g.A (j+1) * g.A j) u ≤ T g j z := by
    rintro _ ⟨a,b,rfl⟩
    exact (T g j z).add_mem ((T g j z).smul_mem a hu)
      ((T g j z).smul_mem b (heavy_stable g j hu))
  apply le_antisymm _ (sub hw)
  intro u hu
  by_contra h
  have hne : u ≠ 0 := fun e => h (e.symm ▸ (D _ _).zero_mem)
  have ht := D_top (heavy_irr g j) hn hne (D_disjoint (heavy_irr g j) h)
  have hfull : ⊤ ≤ T g j z := ht ▸ sup_le (sub hw) (sub hu)
  apply hz
  apply (g.unitA (j+1)).mul_left_cancel
  rw [mul_zero]
  apply beta_sep
  intro v
  rw [beta_sym]
  exact (T_iff g j z v).mp (hfull Submodule.mem_top) z (memD _ _)

include gt in
/-- A blocking heavy plane through a candidate point cannot be the previous
heavy plane in the label's own triple. The base z needs to be nonzero. -/
theorem no_self (i : Fin 3) {x y z : M F} (hx : IsUnit x) (hy : IsUnit y)
    (hd : y ∈ D (g.K i) x) (hz : y ∈ T g (i+2) z) (hn : z ≠ 0) :
    ¬ ∀ v, v ∈ T g i x → g.K (i+1) * v ∈ T g (i+2) z := by
  intro h
  obtain ⟨w, hw, he⟩ := T_as_D_unit g i hx
  have hw' : w ∈ T g i x := he.symm ▸ memD _ _
  have e := T_nonzero_as_D g (i+2) hn (h w hw') ((g.unitK _).mul hw).ne_zero
  rw [e, c_three] at hz
  obtain ⟨a, b, hab⟩ := hz
  have step := gt.step (i+1)
  rw [c_other, c_two] at step
  have hmem : a • w + b • ((g.A (i+1) * g.A i) * w) ∈ T g i x := by
    rw [he]
    exact ⟨a, b, rfl⟩
  apply no_self_point g gt i hy hd hmem
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc (g.K (i+1)), step, Matrix.mul_assoc]
  exact hab.symm

end Orth.Asy
