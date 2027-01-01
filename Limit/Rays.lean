import Forms
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Representatives of at least half the projective points,
with prescribed determinant character. -/
namespace Orth.Asy
open Matrix Module Finset

variable {F : Type} [Field F] {K x : M F}

def ray (K x : M F) : Option F → M F
  | none => x
  | some t => t • x + K*x

theorem ray_mem (K x : M F) (t : Option F) : ray K x t ∈ D K x := by
  cases t with
  | none => exact memD K x
  | some t => exact (D K x).add_mem ((D K x).smul_mem _ (memD K x)) (K_mem K x)

theorem ray_unit (h : Irr K) (hx : IsUnit x) (t : Option F) : IsUnit (ray K x t) := by
  cases t with
  | none => exact hx
  | some t =>
    simpa [pencil,add_mul,Matrix.smul_mul,ray] using
      (pencil_unit h (a := t) (b := 1) (Or.inr one_ne_zero)).mul hx

theorem ray_span {s t : Option F} (hne : s ≠ t) {U : Submodule F (M F)}
    (hs : ray K x s ∈ U) (ht : ray K x t ∈ U) : D K x ≤ U := by
  have hx : x ∈ U := by
    cases s with
    | none => exact hs
    | some a =>
      cases t with
      | none => exact ht
      | some b =>
        have h : a - b ≠ 0 := sub_ne_zero.mpr (fun e => hne (congrArg some e))
        have hv := U.sub_mem hs ht
        rw [ray,ray,add_sub_add_right_eq_sub,← sub_smul] at hv
        simpa [smul_smul,h] using U.smul_mem (a-b)⁻¹ hv
  have hk : K*x ∈ U := by
    have get (z : F) (hz : ray K x (some z) ∈ U) : K*x ∈ U := by
      rw [ray] at hz
      simpa using U.sub_mem hz (U.smul_mem z hx)
    cases s with
    | some a => exact get a hs
    | none =>
      cases t with
      | some b => exact get b ht
      | none => exact (hne rfl).elim
  rintro y ⟨a,b,rfl⟩
  exact U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hk)

structure Choice (K x : M F) (k : ℕ) where
  point : Fin k → M F
  mem : ∀ t, point t ∈ D K x
  unit : ∀ t, IsUnit (point t)
  sign : ∀ t, IsSquare (point t).det
  span : ∀ {s t}, s ≠ t → ∀ U : Submodule F (M F), point s ∈ U → point t ∈ U → D K x ≤ U

variable [Fintype F]

theorem choices (h : Irr K) (hk : ¬IsSquare K.det) (hx : IsUnit x)
    {k : ℕ} (he : 2*k = Fintype.card F + 1) : Nonempty (Choice K x k) := by
  classical
  have hu : IsUnit K := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun eq => hk (eq.symm ▸ IsSquare.zero)))
  let P (s : Option F) := IsSquare (ray K x s).det
  have ht := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,Fintype.card_option,← he] at ht
  by_cases hm : k ≤ #(univ.filter P)
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin k) ≤
        Fintype.card ↥(univ.filter P) by rwa [Fintype.card_fin,Fintype.card_coe])
    exact ⟨⟨fun i => ray K x (f i).val,fun _ => ray_mem _ _ _,fun _ => ray_unit h hx _,
      fun i => (mem_filter.mp (f i).property).2,fun hne _ =>
        ray_span (fun e => hne (f.injective (Subtype.ext e)))⟩⟩
  let T := univ.filter (fun t => ¬P t)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin k) ≤ Fintype.card ↥T by
    rw [Fintype.card_fin,Fintype.card_coe]
    unfold T
    omega)
  refine ⟨⟨fun i => ray K (K*x) (f i).val,fun i => D_sub (K_mem K x) (ray_mem _ _ _),
    fun i => ray_unit h (hu.mul hx) _,?_,?_⟩⟩
  · intro i
    have h₁ : ray K (K*x) (f i).val = K * ray K x (f i).val := by
      cases (f i).val <;> simp [ray,mul_add]
    have h₂ : ¬ IsSquare (ray K x (f i).val).det := (mem_filter.mp (f i).property).2
    have hn := (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
      (ray_unit h (hu.mul hx) (f i).val)))
    rw [← quadraticChar_one_iff_isSquare hn,h₁,det_mul,map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr hk,quadraticChar_neg_one_iff_not_isSquare.mpr h₂]
    norm_num
  · intro s t hne U hs ht'
    rw [← D_eq h (K_mem K x) (hu.mul hx).ne_zero]
    exact ray_span (fun e => hne (f.injective (Subtype.ext e))) hs ht'

end Orth.Asy
