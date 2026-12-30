import Block2401

/-! Inverse identities for a representative of every orbit of pairs. -/
namespace Orth.Seven
set_option maxRecDepth 8192
set_option maxHeartbeats 13000000
private theorem region0 : ∀ j : Label, 0 < j → OK 0 j := by decide +kernel
private theorem region1 : ∀ j : Label, 1 < j → OK 1 j := by decide +kernel
private theorem region2 : ∀ j : Label, 2 < j → OK 2 j := by decide +kernel
private theorem region3 : ∀ j : Label, 3 < j → OK 3 j := by decide +kernel
private theorem region4 : ∀ j : Label, 4 < j → OK 4 j := by decide +kernel
private theorem region5 : ∀ j : Label, 5 < j → OK 5 j := by decide +kernel

theorem checked (i j : Label) (small : i.val < 6) (h : i < j) : OK i j := by
  have rule : ∀ i : Label, i.val < 6 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases rule i small with rfl|rfl|rfl|rfl|rfl|rfl
  · exact region0 _ h
  · exact region1 _ h
  · exact region2 _ h
  · exact region3 _ h
  · exact region4 _ h
  · exact region5 _ h
end Orth.Seven

