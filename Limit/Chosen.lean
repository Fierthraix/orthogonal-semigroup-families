import Incidence
import Cycle
import AsymSync
import Blocking

/-! Deleting a fixed number of synchronized triples clears both incidences
of every surviving label's chosen point. -/
namespace Orth.Asy
open Finset

variable {F : Type} [Field F] [NeZero (2 : F)] [Fintype F] [DecidableEq F]

private theorem rotate_one (i : Fin 3) : i+1+1 = i+2 := by decide +revert
private theorem rotate_two (i : Fin 3) : i+1+2 = i := by decide +revert

/-- The direct and reverse blockers of a candidate belong to the same triple.
Use the fixed-size deletion count to select a cleared family. -/
theorem chosen (g : Data F) {t : F} (gt : TripleMatrix.Good t g.A) {k : ℕ}
    (o : Options g k) (hk : 0 < k) (m : ℕ) (hm : m ≤ Fintype.card (Idx F)) :
    ∃ S : Finset (Label F), ∃ f : Label F → Fin k, Clear g o S f ∧
      Fintype.card (Label F) * ((Fintype.card (Idx F)-1).choose m -
        (Fintype.card (Idx F)-(k+1)).choose m) ≤
        (Fintype.card (Idx F)).choose m * S.card := by
  classical
  obtain ⟨e, he⟩ := sync g t gt (cycle_mem g gt)
  let own (a : Label F) := e a.1 a.2
  let d (a : Label F) (s : Fin k) := heavyIndex g (a.1+2) ((o a).unit s)
  have hd (a : Label F) (s : Fin k) : Direct g o a s (d a s) := heavyIndex_mem _ _ _
  let slot (a : Label F) (s : Fin k) := e (a.1+2) (d a s)
  let spots (a : Label F) := univ.image (slot a)
  have inj (a : Label F) : Function.Injective (slot a) := by
    intro s u h
    have eq := (e (a.1+2)).injective h
    exact direct_inj g o a s u (d a u) (eq ▸ hd a s) (hd a u)
  have card (a : Label F) : (spots a).card = k := by
    rw [show spots a = univ.image (slot a) from rfl, card_image_of_injective _ (inj a),
      card_univ, Fintype.card_fin]
  have avoid (a : Label F) : own a ∉ spots a := by
    intro h
    obtain ⟨s, _, eq⟩ := mem_image.mp h
    apply no_self g gt a.1 (base_unit a.2) ((o a).unit s) ((o a).mem s)
      (hd a s) (base_unit _).ne_zero
    intro v hv
    have tr := he (a.1+1) a.2 v
    rw [rotate_one, rotate_two] at tr
    change e (a.1+2) (d a s) = e a.1 a.2 at eq
    rw [← eq, Equiv.symm_apply_apply] at tr
    exact tr hv
  obtain ⟨B, _, hB⟩ := Blocking.select own spots avoid card hm
  let S := univ.filter (fun a => own a ∉ B ∧ ¬Disjoint B (spots a))
  have good (a : Label F) (ha : a ∈ S) : own a ∉ B ∧ ¬Disjoint B (spots a) :=
    (mem_filter.mp ha).2
  have pick (a : Label F) : ∃ s : Fin k, a ∈ S → slot a s ∈ B := by
    by_cases ha : a ∈ S
    · obtain ⟨j, hj, hj'⟩ := not_disjoint_iff.mp (good a ha).2
      obtain ⟨s, _, rfl⟩ := mem_image.mp hj'
      exact ⟨s, fun _ => hj⟩
    exact ⟨⟨0, hk⟩, fun h => (ha h).elim⟩
  choose f hf using pick
  refine ⟨S, f, ?_, hB⟩
  intro a ha b hb hab
  constructor
  · intro h
    have eq : d b (f b) = a.2 :=
      certain g _ ((o b).unit (f b)).ne_zero (hd b (f b)) h
    have hs : slot b (f b) = own a := by
      unfold slot own
      rw [eq, hab, rotate_two]
    exact (good a ha).1 (hs ▸ hf b hb)
  · intro h
    have tr := he a.1 (d a (f a)) _ (hd a (f a))
    have eq : (e (a.1+1)).symm (slot a (f a)) = b.2 :=
      certain g _ ((g.unitK a.1).mul ((o a).unit (f a))).ne_zero tr h
    have hs : slot a (f a) = own b := by
      unfold own
      rw [hab, ← eq, Equiv.apply_symm_apply]
    exact (good b hb).1 (hs ▸ hf a ha)

end Orth.Asy
