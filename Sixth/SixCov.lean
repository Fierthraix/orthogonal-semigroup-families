import OrthFourth

/-! Vanishing covariance of centralizer counts in orthogonal rectangular groups.
The conjugation action is on a fixed copy of each chart group in X. -/

namespace Orth.Six
open OrthCost Finset Function Trace

namespace Cov

variable {X : Type*} (c d : Chart X) (e : X)

/-- Both outer coordinates are fixed at a common base point, so this is a
semigroup action even when the two rectangular indices differ. -/
def conjAct (x u : X) : X :=
  c.d.symm ((c.d e).1, (c.d x).2.1 * (c.d u).2.1 * (c.d x).2.1⁻¹, (c.d e).2.2)

theorem action (x y u : X) : conjAct c e x (conjAct c e y u) = conjAct c e (c.op x y) u := by
  simp only [conjAct, Chart.law, Equiv.apply_symm_apply,mul_inv_rev,mul_assoc]

private def copyG (a b : X) := c.d.symm ((c.d a).1,(c.d b).2.1,(c.d a).2.2)

private theorem fixed_iff (x u : X) :
    conjAct c e x u = u ↔ copyG c e u = u ∧
      (c.d u).2.1 * (c.d x).2.1 = (c.d x).2.1 * (c.d u).2.1 := by
  conv_lhs => rw [← c.d.injective.eq_iff]
  conv_rhs => lhs; rw [← c.d.injective.eq_iff]
  simp only [conjAct, copyG, Equiv.apply_symm_apply, Prod.ext_iff, mul_inv_eq_iff_eq_mul]
  tauto

private theorem center_iff (x u : X) :
    c.op u x = c.op x u ↔ copyG c x u = u ∧
      (c.d u).2.1 * (c.d x).2.1 = (c.d x).2.1 * (c.d u).2.1 := by
  conv_lhs => rw [← c.d.injective.eq_iff]
  conv_rhs => lhs; rw [← c.d.injective.eq_iff]
  simp only [c.law, copyG, Equiv.apply_symm_apply, Prod.ext_iff]
  grind

private theorem copy_twice (x y u : X) : copyG c x (copyG c y u) = copyG c x u := by
  simp [copyG]

theorem fixed (x : X) :
    Nat.card {u // conjAct c e x u = u} = Nat.card (CenterAt c.op x) := by
  refine Nat.card_congr
    { toFun := fun u => ⟨copyG c x u.val,(center_iff _ _ _).mpr ⟨copy_twice _ _ _ _,?_⟩⟩
      invFun := fun u => ⟨copyG c e u.val,(fixed_iff _ _ _ _).mpr ⟨copy_twice _ _ _ _,?_⟩⟩
      left_inv := fun u => Subtype.ext ((copy_twice _ _ _ _).trans
        ((fixed_iff _ _ _ _).mp u.property).1)
      right_inv := fun u => Subtype.ext ((copy_twice _ _ _ _).trans
        ((center_iff _ _ _).mp u.property).1) }
  · simpa only [copyG,Equiv.apply_symm_apply] using ((fixed_iff c e x u.val).mp u.property).2
  · simpa only [copyG,Equiv.apply_symm_apply] using ((center_iff c x u.val).mp u.property).2

private def turn (g : c.G) (x : X) := c.d.symm ((c.d x).1,(c.d x).2.1 * g,(c.d x).2.2)

private theorem turn_bij (g : c.G) : Bijective (turn c g) := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨turn c g⁻¹,?_,?_⟩ <;> intro x <;> simp [turn]

private theorem invariant (x u v : X) :
    rightCount (conjAct c e) (conjAct c e x u) v = rightCount (conjAct c e) u v := by
  let r := Equiv.ofBijective _ (turn_bij c (c.d x).2.1)
  have step (y : X) : conjAct c e y (conjAct c e x u) = conjAct c e (r y) u := by
    rw [action]
    simp [r,turn,conjAct,c.law]
  unfold rightCount
  exact Nat.card_congr
    { toFun := fun y => ⟨r y.val,(step _).symm.trans y.property⟩
      invFun := fun y => ⟨r.symm y.val,by rw [step,r.apply_symm_apply,y.property]⟩
      left_inv := fun y => Subtype.ext (r.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (r.apply_symm_apply _) }

variable [Fintype X]

private theorem sum_test (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then (1 : ℤ) else 0) = ↑(Nat.card {x // P x}) := by
  classical
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem sum_pairs (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ u : X × X, if P u.1 ∧ Q u.2 then (1 : ℤ) else 0) =
      ↑(Nat.card {x // P x}) * ↑(Nat.card {y // Q y}) := by
  rw [Fintype.sum_prod_type,← sum_test P,← sum_test Q,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : P x <;> simp [h]

private theorem entry [DecidableEq X] (f g : Op X) (u v : X × X) :
    M f g u v = ∑ x, if act f g x u = v then 1 else 0 := by
  exact (sum_test (fun x => act f g x u = v)).symm

private theorem square_entry (h : Pair c.op d.op) (u v : X × X) :
    (M (conjAct c e) (conjAct d e) * M (conjAct c e) (conjAct d e)) u v =
      ↑(rightCount (conjAct c e) u.1 v.1) * ↑(rightCount (conjAct d e) u.2 v.2) := by
  classical
  let i : X × X ≃ X × X := Equiv.ofBijective _ h
  let K (w : X × X) : ℤ :=
    if conjAct c e w.1 u.1 = v.1 ∧ conjAct d e w.2 u.2 = v.2 then 1 else 0
  have ht (x y : X) : (if act (conjAct c e) (conjAct d e) y
      (act (conjAct c e) (conjAct d e) x u) = v then (1 : ℤ) else 0) = K (i (y,x)) := by
    unfold act
    rw [action,action]
    exact if_congr Prod.ext_iff rfl rfl
  rw [Trace.mul_entry]
  simp only [entry,ht]
  rw [sum_comm,← Fintype.sum_prod_type (fun w : X × X => K (i w)),Equiv.sum_comp]
  exact sum_pairs (fun x => conjAct c e x u.1 = v.1) (fun y => conjAct d e y u.2 = v.2)

private theorem trace_eq (h : Pair c.op d.op) :
    let P := M (conjAct c e) (conjAct d e)
    (Fintype.card X : ℤ) * P.trace = (P * P).trace := by
  classical
  intro P
  have cube : P * (P * P) = (Fintype.card X : ℤ) • (P * P) := by
    ext u v
    unfold P
    rw [Trace.mul_entry,Matrix.smul_apply]
    simp only [square_entry c d e h,act,invariant,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  let N := (Fintype.card X : ℤ) • P - P * P
  have hN : N * P = 0 := by
    unfold N
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,cube,sub_self]
  have hnil : IsNilpotent N := by
    use 2
    rw [pow_two]
    change N * ((Fintype.card X : ℤ) • P - P * P) = 0
    rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,hN,smul_zero,zero_mul,sub_zero]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  unfold N at ht
  rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,sub_eq_zero] at ht
  exact ht

noncomputable def count (c : Chart X) (x : X) : ℤ := ↑(Nat.card (CenterAt c.op x))

private theorem sum_diag :
    (∑ u, (rightCount (conjAct c e) u u : ℤ)) = ∑ x, count c x := by
  classical
  simp only [rightCount,← sum_test]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ =>
    (sum_test (fun u => conjAct c e x u = u)).trans (congrArg Nat.cast (fixed c e x)))

private theorem trace_one :
    (M (conjAct c e) (conjAct d e)).trace = ∑ x, count c x * count d x := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,entry]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold count
  rw [← fixed c e x,← fixed d e x,← sum_pairs (fun u => conjAct c e x u = u)
    (fun v => conjAct d e x v = v)]
  exact sum_congr rfl (fun u _ => if_congr Prod.ext_iff rfl rfl)

/-- Orthogonality implies zero covariance between the two centralizer counts. -/
theorem covariance (h : Pair c.op d.op) :
    (Fintype.card X : ℤ) * (∑ x, count c x * count d x) =
      (∑ x, count c x) * (∑ x, count d x) := by
  cases isEmpty_or_nonempty X with
  | inl h₀ => simp
  | inr h₀ =>
    obtain ⟨x⟩ := h₀
    have ht := trace_eq c d x h
    dsimp only at ht
    rw [trace_one] at ht
    rw [ht,← sum_diag c x,← sum_diag d x]
    simp only [Matrix.trace,Matrix.diag_apply,square_entry c d x h,Fintype.sum_prod_type,
      sum_mul,mul_sum]
    rw [sum_comm]

/-- Pairwise vanishing covariances and a constant sum force each count to
be constant, by summing the squares of centered counts. -/
private theorem constant {A : Type*} [Fintype A] (w : A → X → ℤ) (K : ℤ)
    (hs : ∀ x, (∑ j, w j x) = K)
    (hc : ∀ i j, i ≠ j → (Fintype.card X : ℤ) * (∑ x, w i x * w j x) =
      (∑ x, w i x) * (∑ x, w j x))
    (i : A) (u v : X) : w i u = w i v := by
  classical
  let n : ℤ := Fintype.card X
  let b := ∑ x, w i x
  let z (x : X) := n * w i x - b
  have hz : ∑ x, z x = 0 := by
    simp only [z,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    exact sub_self _
  have mixed (j : A) (hne : j ≠ i) : ∑ x, z x * w j x = 0 := by
    simp only [z,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    exact sub_eq_zero.mpr (hc i j (Ne.symm hne))
  have same : ∑ x, z x * w i x = 0 := by
    calc
      _ = ∑ j, ∑ x, z x * w j x :=
        (sum_eq_single i (fun j _ h => mixed j h) (by simp)).symm
      _ = 0 := by
        rw [sum_comm]
        simp only [← mul_sum,hs,← sum_mul,hz,zero_mul]
  have zero : ∑ x, z x ^ 2 = 0 := by
    have he (x : X) : z x ^ 2 = n * (z x * w i x) - b * z x := by
      unfold z
      ring
    simp only [he,sum_sub_distrib,← mul_sum,same,hz,mul_zero,sub_zero]
  have vanish (x : X) : z x = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (z y))).mp zero x
      (mem_univ _))
  let _ : Nonempty X := ⟨u⟩
  have hn : n ≠ 0 := (Int.natCast_pos.mpr Fintype.card_pos).ne'
  exact mul_left_cancel₀ hn ((sub_eq_zero.mp (vanish u)).trans (sub_eq_zero.mp (vanish v)).symm)

end Cov

/-- At equality in the commuting-pair budget, all elements of each local
group commute with its base point. No condition on the group orders is needed. -/
theorem centers_full {A X : Type*} [Fintype A] [Fintype X] {f : A → Op X}
    (h : Family f) (hb : ∀ i, Balanced (f i)) (hr : Described f)
    (hC : ∀ x : X, (∑ i, Nat.card (CenterAt (f i) x)) + 1 = Fintype.card X + Fintype.card A)
    (i : A) (e : X) : Nat.card (Intersection (f i) e) ≤ Nat.card (CenterAt (f i) e) := by
  obtain ⟨d,rfl,_⟩ := hr
  let K := (Fintype.card X : ℤ) + Fintype.card A - 1
  have hs (x : X) : (∑ j, Cov.count (d j) x) = K := by
    unfold K Cov.count
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hC x
  let c := d i
  let u := c.d.symm ((c.d e).1,1,(c.d e).2.2)
  have hu : c.op u u = u := by simp [u,Chart.op]
  have ha : Assoc c.op := h.1 i
  have he : Nat.card (CenterAt c.op u) = Nat.card (CenterAt c.op e) := by
    have eq := Cov.constant (fun j => Cov.count (d j)) K hs
      (fun j k hjk => Cov.covariance (d j) (d k) (h.2 j k hjk)) i u e
    exact Int.ofNat_injective eq
  change Nat.card (Intersection c.op e) ≤ Nat.card (CenterAt c.op e)
  rw [Profile.intersection_constant ha (hb i) e u,← he]
  have commute (x : Intersection c.op u) : c.op x.val u = c.op u x.val := by
    have hl : c.op u x.val = x.val := by
      obtain ⟨w,hw⟩ := x.property.1
      rw [← hw,← ha,hu]
    obtain ⟨v,hv⟩ := x.property.2
    change c.op v u = x.val at hv
    rw [hl,← hv,ha,hu]
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val,commute x⟩)
    (fun _ _ heq => Subtype.ext (congrArg (fun y : CenterAt c.op u => y.val) heq))

end Orth.Six
