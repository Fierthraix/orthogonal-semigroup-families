import OrthRect
import OrthPQ

/-!
A description of families by coordinate maps on X.
The two sets to compare for any pair of operations are computed independently
on X. The resulting disjointness tests require no associative operation search.
-/
namespace Orth

universe u
variable {X : Type u} {A : Type*}

structure Chart (X : Type u) where
  L : Type u
  R : Type u
  G : Type u
  mul : Group G
  d : X ≃ L × G × R

attribute [instance] Chart.mul

def Chart.op (c : Chart X) (x y : X) :=
  c.d.symm ((c.d x).1,(c.d x).2.1 * (c.d y).2.1,(c.d y).2.2)

theorem Chart.law (c : Chart X) (x y : X) :
    c.d (c.op x y) = ((c.d x).1,(c.d x).2.1 * (c.d y).2.1,(c.d y).2.2) :=
  c.d.apply_symm_apply _

theorem Chart.assoc (c : Chart X) (x y z : X) :
    c.op (c.op x y) z = c.op x (c.op y z) := by
  apply c.d.injective
  simp only [Chart.law,mul_assoc]

def Chart.rows (c d : Chart X) : Set (c.G × d.G) :=
  {s | ∃ x y, x ≠ y ∧ (c.d x).1 = (c.d y).1 ∧ (d.d x).1 = (d.d y).1 ∧
    ((c.d x).2.1⁻¹ * (c.d y).2.1, (d.d x).2.1⁻¹ * (d.d y).2.1) = s}

def Chart.cols (c d : Chart X) : Set (c.G × d.G) :=
  {s | ∃ x y, x ≠ y ∧ (c.d x).2.2 = (c.d y).2.2 ∧ (d.d x).2.2 = (d.d y).2.2 ∧
    ((c.d x).2.1 * (c.d y).2.1⁻¹, (d.d x).2.1 * (d.d y).2.1⁻¹) = s}

def Compatible (c d : Chart X) : Prop :=
  (1,1) ∉ c.rows d ∧ (1,1) ∉ c.cols d ∧ Disjoint (c.rows d) (c.cols d)

theorem Chart.coincide (c : Chart X) (x y z w : X) :
    c.op x y = c.op z w ↔ (c.d x).1 = (c.d z).1 ∧ (c.d y).2.2 = (c.d w).2.2 ∧
    (c.d x).2.1⁻¹ * (c.d z).2.1 = (c.d y).2.1 * (c.d w).2.1⁻¹ := by
  rw [← c.d.injective.eq_iff, c.law, c.law]
  simp only [Prod.mk.injEq,eq_mul_inv_iff_mul_eq,mul_assoc,inv_mul_eq_iff_eq_mul]
  exact and_congr_right fun _ => and_comm.trans (and_congr_right fun _ => eq_comm)

theorem chart_test [Finite X] (c d : Chart X) : Pair c.op d.op ↔ Compatible c d := by
  constructor
  · intro h
    have uniq (a b e k : X) (hc : c.op a b = c.op e k) (hd : d.op a b = d.op e k) :
        a = e ∧ b = k := Prod.mk.inj (h.1 (Prod.ext hc hd) : (a,b) = (e,k))
    refine ⟨?_,?_,Set.disjoint_left.mpr ?_⟩
    · rintro ⟨x,z,hxz,ha,hb,hp⟩
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      exact hxz (uniq x x z x ((c.coincide _ _ _ _).mpr ⟨ha,rfl,by simpa using h1⟩)
        ((d.coincide _ _ _ _).mpr ⟨hb,rfl,by simpa using h2⟩)).1
    · rintro ⟨y,w,hyw,ha,hb,hp⟩
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      exact hyw (uniq y y y w ((c.coincide _ _ _ _).mpr ⟨rfl,ha,by simpa using h1.symm⟩)
        ((d.coincide _ _ _ _).mpr ⟨rfl,hb,by simpa using h2.symm⟩)).2
    · rintro t ⟨x,z,hxz,ha,hb,hp⟩ ⟨y,w,_,he,hk,hq⟩
      obtain ⟨h1,h2⟩ := Prod.mk.inj (hp.trans hq.symm)
      exact hxz (uniq x y z w ((c.coincide _ _ _ _).mpr ⟨ha,he,h1⟩)
        ((d.coincide _ _ _ _).mpr ⟨hb,hk,h2⟩)).1
  · rintro ⟨hr,hc,hd⟩
    apply Function.Injective.bijective_of_finite
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    obtain ⟨ha,hb,hp⟩ := (c.coincide x y z w).mp (Prod.mk.inj he).1
    obtain ⟨hg,hk,hq⟩ := (d.coincide x y z w).mp (Prod.mk.inj he).2
    by_cases hx : x = z
    · subst z
      by_cases hy : y = w
      · rw [hy]
      exact (hc ⟨y,w,hy,hb,hk,by rw [← hp,← hq]; simp⟩).elim
    by_cases hy : y = w
    · subst w
      exact (hr ⟨x,z,hx,ha,hg,by rw [hp,hq]; simp⟩).elim
    exact (Set.disjoint_left.mp hd ⟨x,z,hx,ha,hg,rfl⟩ ⟨y,w,hy,hb,hk,by rw [hp,hq]⟩).elim

def Described (f : A → Op X) : Prop :=
  ∃ d : A → Chart X, f = (fun i => (d i).op) ∧ ∀ i j, i ≠ j → Compatible (d i) (d j)

theorem describe [Finite X] {f : A → Op X} (h : Family f)
    (hr : ∀ i, Rectangular (f i)) : Described f := by
  have ex (i : A) : ∃ c : Chart X, f i = c.op := by
    obtain ⟨_,_,_,_,_,_,g,d,hd⟩ := hr i
    refine ⟨⟨_,_,_,g,d⟩,?_⟩
    funext x y
    apply d.injective
    exact (hd x y).trans (d.apply_symm_apply _).symm
  choose c hc using ex
  refine ⟨c,funext hc,?_⟩
  intro i j hij
  apply (chart_test _ _).mp
  rw [← hc i,← hc j]
  exact h.2 _ _ hij

theorem Described.family [Finite X] {f : A → Op X} (h : Described f) : Family f := by
  obtain ⟨d,rfl,hd⟩ := h
  exact ⟨fun i => (d i).assoc, fun i j he => (chart_test _ _).mpr (hd i j he)⟩

variable [Fintype X] [Fintype A] {p : ℕ} {f : A → Op X}

theorem cube_classification (hp : Nat.Prime p) (hn : Fintype.card X = p^3)
    (hm : Fintype.card A = p^2+p+1) : Family f ↔ Described f :=
  ⟨fun h => describe h (cube_rectangular hp hn h hm),Described.family⟩

theorem odd_square_classification (hp : Nat.Prime p) (ho : Odd p)
    (hn : Fintype.card X = p^2) (hm : Fintype.card A = 3*(p+1)/2) :
    Family f ↔ Described f :=
  ⟨fun h => describe h (square_rectangular hp ho hn h hm),Described.family⟩

def Few (n : ℕ) : Prop :=
  ∀ a b c : ℕ, a*b*c = n → a = 1 ∨ b = 1 ∨ c = 1

theorem twoOfPrime {a b : ℕ} (h : a*b ∣ p) (hp : Nat.Prime p) : a = 1 ∨ b = 1 := by
  rcases (Nat.dvd_prime hp).mp h with he | he
  · exact .inl (Nat.eq_one_of_mul_eq_one_right he)
  rcases (Nat.dvd_prime hp).mp (show a ∣ p from ⟨b,he.symm⟩) with ha | ha
  · exact .inl ha
  rw [ha] at he
  exact .inr (Nat.eq_of_mul_eq_mul_left hp.pos (he.trans (Nat.mul_one _).symm))

theorem few_prime (hp : Nat.Prime p) : Few p := by
  intro a b c he
  exact (twoOfPrime (show a*b ∣ p from ⟨c,he.symm⟩) hp).imp_right Or.inl

theorem few_pq {q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) : Few (p*q) := by
  intro a b c he
  have hd : p ∣ a*b*c := he.symm ▸ Nat.dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd with hab | ⟨d,rfl⟩
  · rcases hp.dvd_mul.mp hab with ⟨d,rfl⟩ | ⟨d,rfl⟩
    · have hh : b*c ∣ q := ⟨d,Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← he]; ring)⟩
      exact .inr (twoOfPrime hh hq)
    have hh : a*c ∣ q := ⟨d,Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← he]; ring)⟩
    exact (twoOfPrime hh hq).imp_right Or.inr
  · have hh : a*b ∣ q := ⟨d,Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← he]; ring)⟩
    exact (twoOfPrime hh hq).imp_right Or.inl

open OrthCost

theorem full_of_one {g : Op X} (ha : Assoc g) (hb : Balanced g) (s : X)
    (h : Nat.card (Fiber g s) = 1) (t : X) : t ∈ Row g s := by
  have hn := factor ha hb s
  rw [h,one_mul] at hn
  have bij := (Nat.bijective_iff_injective_and_card (@Subtype.val X (· ∈ Row g s))).mpr
    ⟨Subtype.val_injective,hn⟩
  obtain ⟨u,rfl⟩ := bij.2 t
  exact u.property

theorem few_rigid (hf : Few (Fintype.card X)) (h : Family f)
    (hm : 1 < Fintype.card A) : Rigid f := by
  intro i x y s t he
  have a : Assoc (f i) := h.1 i
  have b : Balanced (f i) := balanced h hm i
  have ht := triple_factor a b s
  rw [Nat.card_eq_fintype_card (α := X)] at ht
  rcases hf _ _ _ ht with hl | hr | hc
  · obtain ⟨k,rfl⟩ := full_of_one a b s hl t
    rw [← a,← a,he]
  · have hh := cancel a.rev_op b.rev_op s s
      (full_of_one a.rev_op b.rev_op s hr x) (full_of_one a.rev_op b.rev_op s hr y) he
    rw [hh]
  · have hss : Nat.card (Intersection (f i) (f i x t)) = 1 :=
      (PQ.same_inter_size a b _ s).trans hc
    let _ : Subsingleton (Intersection (f i) (f i x t)) := (Nat.card_eq_one_iff_unique.mp hss).1
    have h1 : f i x t ∈ Intersection (f i) (f i x t) :=
      ⟨self_mem a b _,self_mem a.rev_op b.rev_op _⟩
    have h2 : f i y t ∈ Intersection (f i) (f i x t) := by
      constructor
      · rw [row_eq a b (x := x) ⟨t,rfl⟩,← row_eq a b (x := x) (y := f i x s) ⟨s,rfl⟩,
          he,row_eq a b (x := y) ⟨s,rfl⟩]
        exact ⟨t,rfl⟩
      · rw [row_eq a.rev_op b.rev_op (x := t) (y := f i x t) ⟨x,rfl⟩]
        exact ⟨y,rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨_,h1⟩ : Intersection (f i) (f i x t)) ⟨_,h2⟩)

theorem few_classification [Nonempty X] (hf : Few (Fintype.card X))
    (hm : 1 < Fintype.card A) : Family f ↔ Described f :=
  ⟨fun h => describe h (rectangular h hm (few_rigid hf h hm)),Described.family⟩

theorem pq_classification {q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hn : Fintype.card X = p*q) (hm : 1 < Fintype.card A) : Family f ↔ Described f := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; exact Nat.mul_pos hp.pos hq.pos)
  exact few_classification (by rw [hn]; exact few_pq hp hq) hm

theorem prime_classification (hp : Nat.Prime p)
    (hn : Fintype.card X = p) (hm : 1 < Fintype.card A) : Family f ↔ Described f := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; exact hp.pos)
  exact few_classification (by rw [hn]; exact few_prime hp) hm

end Orth
