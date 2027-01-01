import AsymHeavy
import AsymMatrixData

/-! The three heavy-plane systems can be indexed by common triples. -/
namespace Orth.Asy
open Matrix

variable {F : Type} [Field F] [NeZero (2 : F)] [Fintype F]

namespace HeavyCycle

private theorem two_one (i : Fin 3) : i+2+1=i := by decide +revert
private theorem one_one (i : Fin 3) : i+1+1=i+2 := by decide +revert
private theorem two_two (i : Fin 3) : i+2+2=i+1 := by decide +revert
private theorem one_two (i : Fin 3) : i+1+2=i := by decide +revert

variable (g : Data F) {t : F}

noncomputable def anchor (i : Fin 3) (s : Idx F) :=
  base (heavyPerm g (i+2) s)

theorem anchor_unit (i : Fin 3) (s : Idx F) : IsUnit (anchor g i s) :=
  base_unit _

theorem pencil_eq (i : Fin 3) (s : Idx F) :
    T g (i+2) (base s) = D (g.A i * g.A (i+2)) (anchor g i s) := by
  rw [heavyPerm_spec, two_one]
  rfl

/-- Multiplication by K i sends a system i+2 plane to a system i+1 plane.
Determine the receiving plane from just one invertible point. -/
noncomputable def next (i : Fin 3) (s : Idx F) : Idx F :=
  heavyIndex g (i+1) ((g.unitK i).mul (anchor_unit g i s))

theorem carry (h : TripleMatrix.Good t g.A) (i : Fin 3) (s : Idx F) (v : M F)
    (hv : v ∈ T g (i+2) (base s)) :
    g.K i * v ∈ T g (i+1) (base (next g i s)) := by
  have hm : g.K i * anchor g i s ∈ T g (i+1) (base (next g i s)) :=
    heavyIndex_mem _ _ _
  have hs := heavy_stable g (i+1) hm
  rw [one_one] at hs
  rw [pencil_eq] at hv
  obtain ⟨a,b,rfl⟩ := hv
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc (g.K i), h.step, Matrix.mul_assoc]
  exact (T _ _ _).add_mem ((T _ _ _).smul_mem a hm) ((T _ _ _).smul_mem b hs)

theorem close (h : TripleMatrix.Good t g.A)
    (cyc : ∀ (i : Fin 3) (x : M F), g.K (i+1) * (g.K (i+2) * (g.K i*x)) ∈
      D (g.A i * g.A (i+2)) x) (i : Fin 3) (s : Idx F) :
    next g (i+1) (next g (i+2) (next g i s)) = s := by
  let x := anchor g i s
  have h₀ : x ∈ T g (i+2) (base s) := by rw [pencil_eq]; exact memD _ _
  have h₁ := carry g h i s x h₀
  have h₂ := carry g h (i+2) (next g i s) (g.K i * x) (by rw [two_two]; exact h₁)
  rw [two_one] at h₂
  have h₃ := carry g h (i+1) (next g (i+2) (next g i s))
    (g.K (i+2) * (g.K i * x)) (by rw [one_two]; exact h₂)
  rw [one_one] at h₃
  have hu := (g.unitK (i+1)).mul ((g.unitK (i+2)).mul ((g.unitK i).mul (anchor_unit g i s)))
  apply (heavy_unique g (i+2) hu).unique h₃
  rw [pencil_eq]
  exact cyc i x

end HeavyCycle

/-- The three permutations put corresponding heavy planes in a common slot. -/
theorem sync (g : Data F) (t : F) (h : TripleMatrix.Good t g.A)
    (cyc : ∀ (i : Fin 3) (x : M F), g.K (i+1) * (g.K (i+2) * (g.K i*x)) ∈
      D (g.A i * g.A (i+2)) x) :
    ∃ e : Fin 3 → Idx F ≃ Idx F, ∀ (i : Fin 3) (s : Idx F) (v : M F),
      v ∈ T g (i+2) (base s) →
      g.K i * v ∈ T g (i+1) (base ((e (i+1)).symm (e (i+2) s))) := by
  let f := HeavyCycle.next g
  have hc (i : Fin 3) (s : Idx F) : f (i+1) (f (i+2) (f i s)) = s :=
    HeavyCycle.close g h cyc i s
  have inj (i : Fin 3) : Function.Injective (f i) := by
    intro x y eq
    simpa only [hc] using congrArg (fun z => f (i+1) (f (i+2) z)) eq
  let r (i : Fin 3) := Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i))
  let e : Fin 3 → Idx F ≃ Idx F := ![Equiv.refl _, r 2, (r 0).trans (r 2)]
  have he (i : Fin 3) (s : Idx F) : e (i+1) (f i s) = e (i+2) s := by
    fin_cases i
    · rfl
    · exact hc 1 s
    · rfl
  refine ⟨e, ?_⟩
  intro i s v hv
  rw [← he i s, Equiv.symm_apply_apply]
  exact HeavyCycle.carry g h i s v hv

end Orth.Asy
