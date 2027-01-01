import Forms
import AsymMatrixData

/-! Explicit representatives for the heavy planes of the asymmetric construction. -/
namespace Orth.Asy
open Matrix

variable {F : Type} [Field F] {K x : M F}

/-- The product in the opposite order has the same discriminant as the original pencil. -/
theorem heavy_irr (g : Data F) (i : Fin 3) : Irr (g.A (i+1) * g.A i) := by
  have h := g.disc i
  have sub_id (X : M F) : (X - 1).det = X.det - X.trace + 1 := by
    simp [det_fin_two,trace_fin_two]
    ring
  rw [g.rel, trace_sub, sub_id, trace_one, Fintype.card_fin, Nat.cast_ofNat, det_mul] at h
  unfold Irr
  rw [trace_mul_comm, det_mul, mul_comm (g.A (i+1)).det]
  convert h using 2
  ring

private theorem lower_ne (h : Irr K) : K 1 0 ≠ 0 := by
  intro he
  apply h
  rw [isSquare_iff_exists_sq]
  refine ⟨K 0 0 - K 1 1, ?_⟩
  rw [trace_fin_two,det_fin_two,he]
  ring

/-- Each invertible pencil has an upper triangular base representative. -/
theorem D_unit_base (h : Irr K) (hx : IsUnit x) :
    ∃ s : Idx F, D K x = D K (base s) := by
  let b := -(x 1 0)
  let a := (K*x) 1 0
  have ab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! he
    have hz : x 1 0 = 0 := neg_eq_zero.mp he.2
    have hu := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hx)
    have hz' : x 0 0 = 0 := by
      have hm := he.1
      simpa [a, Matrix.mul_apply, Fin.sum_univ_two, hz, lower_ne h] using hm
    exact hu (by simp [det_fin_two, hz, hz'])
  let u := a • x + b • (K*x)
  have um : u ∈ D K x := ⟨a,b,rfl⟩
  have uz : u 1 0 = 0 := by
    simp [u,b,a]
    ring
  have detu : u.det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (isUnit_iff_isUnit_det _).mp
    simpa [pencil, add_mul, Matrix.smul_mul] using (pencil_unit h ab).mul hx
  rw [det_fin_two, uz, mul_zero, sub_zero] at detu
  have up := left_ne_zero_of_mul detu
  have uq := right_ne_zero_of_mul detu
  let s : Idx F := ((u 0 0)⁻¹ * u 0 1, Units.mk0 ((u 0 0)⁻¹ * u 1 1)
    (mul_ne_zero (inv_ne_zero up) uq))
  have he : base s = (u 0 0)⁻¹ • u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [base,s,uz,up]
  refine ⟨s,(D_eq h ?_ (base_unit s).ne_zero).symm⟩
  rw [he]
  exact (D K x).smul_mem _ um

/-- An explicit matrix orthogonal to I and K, acting as conjugation up to scale. -/
def reflector (K : M F) : M F :=
  !![K 1 0, K 1 1 - K 0 0; 0, -(K 1 0)]

theorem reflector_unit (h : Irr K) : IsUnit (reflector K) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [reflector, det_fin_two, lower_ne h]

theorem reflector_left (K : M F) : beta (1 : M F) (reflector K) = 0 := by
  simp [reflector,beta_eval]

theorem reflector_right (K : M F) : beta K (reflector K) = 0 := by
  rw [beta_eval, div_eq_zero_iff]
  left
  simp [reflector]
  ring

private theorem scales_left (A B C : M F) :
    beta (A*B) (A*C) = A.det * beta B C := by
  rw [beta_adj, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, map_smul, smul_eq_mul]

private theorem scales_right (A B C : M F) :
    beta (B*A) (C*A) = A.det * beta B C := by
  rw [beta_trace, beta_trace, adjugate_mul_distrib, Matrix.mul_assoc,
    trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, mul_adjugate,
    Matrix.mul_smul, mul_one, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

/-- A point of the heavy plane which is invertible whenever x is. -/
theorem heavy_contains (g : Data F) (i : Fin 3) (x : M F) :
    g.A (i+1) * (reflector (g.K i) * x) ∈ T g i x := by
  constructor
  · change beta (g.A (i+1) * x) _ = 0
    rw [scales_left, show beta x (reflector (g.K i)*x) = 0 by
      simpa [reflector_left] using scales_right x (1 : M F) (reflector (g.K i)), mul_zero]
  · change beta (g.A (i+1) * (g.K i * x)) _ = 0
    rw [scales_left, scales_right, reflector_right, mul_zero, mul_zero]

/-- The heavy plane is stable under the reversed matrix product. -/
theorem heavy_stable (g : Data F) (i : Fin 3) {x y : M F} (hy : y ∈ T g i x) :
    (g.A (i+1) * g.A i) * y ∈ T g i x := by
  rw [T_iff] at hy ⊢
  intro z hz
  have hz' : g.K i * z + z ∈ D (g.K i) x := (D _ _).add_mem (stable hz) hz
  let P := g.A (i+1) * g.A i
  have h₁ : beta (g.A (i+1) * z) y = 0 := hy _ hz
  have h₂ : beta (P * (g.A (i+1) * z)) y = 0 := by
    have he : g.A i * g.A (i+1) * z = g.K i * z + z := by
      rw [g.rel, Matrix.sub_mul, one_mul, sub_add_cancel]
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g.A i), he]
    exact hy _ hz'
  change beta _ (P*y) = 0
  rw [beta_sym, beta_adj, adj_form, Matrix.sub_mul, Matrix.smul_mul, one_mul,
    map_sub, map_smul, beta_sym y, h₁, beta_sym y, h₂, smul_zero, sub_zero]


variable [NeZero (2 : F)]

private theorem heavy_proper (g : Data F) (i : Fin 3) (hx : IsUnit x) :
    T g i x ≠ ⊤ := by
  intro he
  have h : x ∈ T g i x := he.symm ▸ Submodule.mem_top
  have hd : R (g.A (i+1)) x x = 0 := h.1
  rw [det_eval _ _ (g.tr _)] at hd
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hx)) hd

/-- Any two nonzero points of the heavy plane generate the same reversed pencil. -/
theorem T_as_D (g : Data F) (i : Fin 3) (hx : IsUnit x) {w : M F}
    (hw : w ∈ T g i x) (hne : w ≠ 0) :
    T g i x = D (g.A (i+1) * g.A i) w := by
  let P := g.A (i+1) * g.A i
  have sub {y : M F} (hy : y ∈ T g i x) : D P y ≤ T g i x := by
    rintro _ ⟨a,b,rfl⟩
    exact (T g i x).add_mem ((T g i x).smul_mem a hy)
      ((T g i x).smul_mem b (heavy_stable g i hy))
  apply le_antisymm _ (sub hw)
  intro y hy
  by_contra h
  have hn : y ≠ 0 := fun he => h (he.symm ▸ (D P w).zero_mem)
  have ht := D_top (heavy_irr g i) hne hn (D_disjoint (heavy_irr g i) h)
  exact heavy_proper g i hx (top_unique (ht ▸ sup_le (sub hw) (sub hy)))

theorem T_as_D_unit (g : Data F) (i : Fin 3) (hx : IsUnit x) :
    ∃ w : M F, IsUnit w ∧ T g i x = D (g.A (i+1) * g.A i) w := by
  have hw := (g.unitA (i+1)).mul ((reflector_unit (ID (g := g) i)).mul hx)
  exact ⟨_,hw,T_as_D g i hx (heavy_contains g i x) hw.ne_zero⟩

theorem T_as_base (g : Data F) (i : Fin 3) (s : Idx F) :
    ∃ r : Idx F, T g i (base s) = D (g.A (i+1) * g.A i) (base r) := by
  obtain ⟨w,hw,he⟩ := T_as_D_unit g i (base_unit s)
  obtain ⟨r,hr⟩ := D_unit_base (heavy_irr g i) hw
  exact ⟨r, he.trans hr⟩

variable [Fintype F]

/-- Reindex the heavy planes bijectively by the triangular base representatives. -/
theorem T_base_equiv (g : Data F) (i : Fin 3) :
    ∃ e : Idx F ≃ Idx F, ∀ s, T g i (base s) = D (g.A (i+1) * g.A i) (base (e s)) := by
  classical
  choose f hf using T_as_base g i
  have inj : Function.Injective f := by
    intro a b h
    by_contra hn
    have h₁ := T_skew g i hn
    rw [hf, hf, h] at h₁
    have hm := memD (g.A (i+1) * g.A i) (base (f b))
    exact (base_unit (f b)).ne_zero (Submodule.disjoint_def.mp h₁ _ hm hm)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), hf⟩

noncomputable def heavyPerm (g : Data F) (i : Fin 3) : Idx F ≃ Idx F :=
  Classical.choose (T_base_equiv g i)

theorem heavyPerm_spec (g : Data F) (i : Fin 3) (s : Idx F) :
    T g i (base s) = D (g.A (i+1) * g.A i) (base (heavyPerm g i s)) :=
  Classical.choose_spec (T_base_equiv g i) s


/-- Every invertible matrix lies on a unique heavy plane in each system. -/
theorem heavy_unique (g : Data F) (i : Fin 3) (hx : IsUnit x) :
    ∃! s : Idx F, x ∈ T g i (base s) := by
  obtain ⟨s,hs⟩ := D_unit_base (heavy_irr g i) hx
  let a := (heavyPerm g i).symm s
  have ha : x ∈ T g i (base a) := by
    rw [heavyPerm_spec, show heavyPerm g i a = s from (heavyPerm g i).apply_symm_apply s, ← hs]
    exact memD _ _
  refine ⟨a, ha, ?_⟩
  intro b hb
  by_contra h
  exact hx.ne_zero (Submodule.disjoint_def.mp (T_skew g i h) _ hb ha)

noncomputable def heavyIndex (g : Data F) (i : Fin 3) (hx : IsUnit x) : Idx F :=
  Classical.choose (heavy_unique g i hx).exists

theorem heavyIndex_mem (g : Data F) (i : Fin 3) (hx : IsUnit x) :
    x ∈ T g i (base (heavyIndex g i hx)) :=
  Classical.choose_spec (heavy_unique g i hx).exists

theorem heavyIndex_iff (g : Data F) (i : Fin 3) (hx : IsUnit x) (s : Idx F) :
    heavyIndex g i hx = s ↔ x ∈ T g i (base s) := by
  refine ⟨fun h => h ▸ heavyIndex_mem g i hx, fun h => ?_⟩
  exact (heavy_unique g i hx).unique (heavyIndex_mem g i hx) h

end Orth.Asy
