import OrthFourth
import Mathlib.Data.Finset.Powerset

/-! The finite deletion step of the asymmetric construction.
All hypotheses about the incidence data are explicit. -/
namespace Orth.Blocking
open Finset
variable {A T : Type*} [Fintype A] [Fintype T] [DecidableEq T] {k m : ℕ}

private theorem avoid (u : T) (w : Finset T) :
    ((powersetCard m univ).filter fun S => u ∉ S ∧ Disjoint S w) =
      powersetCard m (univ \ insert u w) := by
  ext S
  simp only [mem_filter,mem_powersetCard,subset_sdiff,subset_univ,true_and]
  rw [disjoint_insert_right, and_comm]

private theorem ways (u : T) (w : Finset T) (hu : u ∉ w) (hw : #w = k) :
    #((powersetCard m univ).filter (fun S => u ∉ S ∧ ¬ Disjoint S w)) =
      (Fintype.card T - 1).choose m - (Fintype.card T - (k+1)).choose m := by
  let U : Finset (Finset T) := powersetCard m univ
  have h₁ : #(U.filter (fun S => u ∉ S)) = (Fintype.card T - 1).choose m := by
    have h := congrArg Finset.card (avoid (m := m) u ∅)
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ] at h
    simpa only [U,disjoint_empty_right,and_true,insert_empty_eq,card_singleton] using h
  have h₂ := congrArg Finset.card (avoid (m := m) u w)
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem hu,
    hw] at h₂
  have h₃ := card_filter_add_card_filter_not (s := U.filter (fun S => u ∉ S))
    (fun S => Disjoint S w)
  rw [filter_filter,filter_filter,h₁] at h₃
  unfold U at h₃
  omega

/-- Delete exactly m triples. A label survives when its own triple
is retained and at least one of its k candidate triples is deleted. -/
theorem select (own : A → T) (spots : A → Finset T)
    (hne : ∀ a, own a ∉ spots a) (hk : ∀ a, #(spots a) = k)
    (hm : m ≤ Fintype.card T) :
    ∃ S : Finset T, #S = m ∧
      Fintype.card A * ((Fintype.card T-1).choose m - (Fintype.card T-(k+1)).choose m) ≤
        (Fintype.card T).choose m *
          #(univ.filter (fun a => own a ∉ S ∧ ¬Disjoint S (spots a))) := by
  let U : Finset (Finset T) := powersetCard m univ
  let W (S : Finset T) := #(univ.filter (fun a => own a ∉ S ∧ ¬Disjoint S (spots a)))
  obtain ⟨S,hS,hmax⟩ := U.exists_max_image W (powersetCard_nonempty.mpr (by rw [card_univ]; exact hm))
  refine ⟨S,(mem_powersetCard.mp hS).2,?_⟩
  have htot := sum_le_sum hmax
  rw [sum_const,smul_eq_mul,show #U = _ from card_powersetCard m univ,card_univ] at htot
  have hc : (∑ R ∈ U, W R) = Fintype.card A *
      ((Fintype.card T-1).choose m - (Fintype.card T-(k+1)).choose m) := by
    simp only [W,card_filter]
    rw [sum_comm]
    have hw (a : A) := ways (m := m) (own a) (spots a) (hne a) (hk a)
    simp only [card_filter] at hw
    simp only [U,hw,sum_const,card_univ,smul_eq_mul]
  rw [hc] at htot
  exact htot


/-- Conditional lower bound from a supplied incidence system of candidate laws.
Associativity is required for each candidate. Orthogonality is required only
for two candidates whose chosen triples do not contain the other label. -/
theorem select_family {X : Type*} [Nontrivial X] (own : A → T) (spots : A → Finset T)
    (hne : ∀ a, own a ∉ spots a) (hk : ∀ a, #(spots a) = k)
    (hm : m ≤ Fintype.card T) (g : A → T → Op X)
    (ass : ∀ a t, t ∈ spots a → OrthCost.Assoc (g a t))
    (pair : ∀ a b t u, a ≠ b → t ∈ spots a → u ∈ spots b →
      own a ≠ u → own b ≠ t → Pair (g a t) (g b u)) :
    ∃ f : Finset (Op X), (∀ l ∈ f, OrthCost.Assoc l) ∧
      (∀ l ∈ f, ∀ r ∈ f, l ≠ r → Pair l r) ∧
      Fintype.card A * ((Fintype.card T-1).choose m - (Fintype.card T-(k+1)).choose m) ≤
        (Fintype.card T).choose m * #f := by
  classical
  obtain ⟨S,_,hs⟩ := select own spots hne hk hm
  let B := univ.filter (fun a => own a ∉ S ∧ ¬Disjoint S (spots a))
  have hb (a : B) : own a.val ∉ S ∧ ¬ Disjoint S (spots a.val) :=
    (mem_filter.mp a.property).2
  choose t ht ht' using fun a : B => not_disjoint_iff.mp (hb a).2
  let f (a : B) := g a.val (t a)
  have hf : Family f := by
    refine ⟨fun a => ass _ _ (ht' a),?_⟩
    intro a b he
    exact pair _ _ _ _ (fun eq => he (Subtype.ext eq)) (ht' a) (ht' b)
      (fun eq => (hb a).1 (eq.symm ▸ ht b)) (fun eq => (hb b).1 (eq.symm ▸ ht a))
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro l hl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    exact hf.1 a
  · intro l hl r hr h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    obtain ⟨b,_,rfl⟩ := mem_image.mp hr
    exact hf.2 a b (fun he => h (congrArg f he))
  rw [card_image_of_injective _ (distinct hf),card_univ,Fintype.card_coe]
  exact hs

/-- The two elimination equations in the asymmetric mixed test. -/
theorem eliminate {F : Type*} [Field F] {a b c d q r u v s t : F}
    (hq : q ≠ 0) (hs : IsSquare q) (hr : ¬ IsSquare r)
    (ha : c = 0 → a ≠ 0) (hd : c = 0 → d ≠ 0)
    (h₁ : u*q + v*b = s*a) (h₂ : v*d = s*c)
    (h₃ : u*a = t*c) (h₄ : u*b + v*r = t*d) : u = 0 ∧ v = 0 := by
  have det : (a*d-b*c)^2 - q*c^2*r ≠ 0 := by
    intro he
    by_cases hc : c = 0
    · simp [hc,ha hc,hd hc] at he
    have heq : r = (a*d-b*c)^2 / (q*c^2) := by
      rw [eq_div_iff (mul_ne_zero hq (pow_ne_zero _ hc)),mul_comm]
      exact (sub_eq_zero.mp he).symm
    exact hr (heq.symm ▸ (IsSquare.sq _).div (hs.mul (IsSquare.sq c)))
  have h₅ : u*q*c - v*(a*d-b*c) = 0 := by linear_combination c*h₁ - a*h₂
  have h₆ : v*r*c - u*(a*d-b*c) = 0 := by linear_combination c*h₄ - d*h₃
  constructor
  · exact (mul_eq_zero.mp (show u*((a*d-b*c)^2 - q*c^2*r) = 0 by
      linear_combination -(a*d-b*c)*h₆ - r*c*h₅)).resolve_right det
  · exact (mul_eq_zero.mp (show v*((a*d-b*c)^2 - q*c^2*r) = 0 by
      linear_combination -(a*d-b*c)*h₅ - q*c*h₆)).resolve_right det

end Orth.Blocking

