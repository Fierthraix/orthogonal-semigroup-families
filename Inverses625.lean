import Block625

/-! Independently checked integer identities for all 1,596 unordered pairs. -/
namespace Orth.Five
set_option maxRecDepth 8192
set_option maxHeartbeats 13000000
private theorem region0 : ∀ i : Label, 0 ≤ i.val → i.val < 3 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region1 : ∀ i : Label, 3 ≤ i.val → i.val < 6 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region2 : ∀ i : Label, 6 ≤ i.val → i.val < 10 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region3 : ∀ i : Label, 10 ≤ i.val → i.val < 14 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region4 : ∀ i : Label, 14 ≤ i.val → i.val < 19 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region5 : ∀ i : Label, 19 ≤ i.val → i.val < 25 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region6 : ∀ i : Label, 25 ≤ i.val → i.val < 32 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region7 : ∀ i : Label, 32 ≤ i.val → i.val < 41 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

private theorem region8 : ∀ i : Label, 41 ≤ i.val → i.val < 57 →
    ∀ j : Label, i < j → OK i j := by decide +kernel

theorem checked (i j : Label) (h : i < j) : OK i j := by
  by_cases b0 : i.val < 3
  · exact region0 i (by omega) b0 j h
  by_cases b1 : i.val < 6
  · exact region1 i (by omega) b1 j h
  by_cases b2 : i.val < 10
  · exact region2 i (by omega) b2 j h
  by_cases b3 : i.val < 14
  · exact region3 i (by omega) b3 j h
  by_cases b4 : i.val < 19
  · exact region4 i (by omega) b4 j h
  by_cases b5 : i.val < 25
  · exact region5 i (by omega) b5 j h
  by_cases b6 : i.val < 32
  · exact region6 i (by omega) b6 j h
  by_cases b7 : i.val < 41
  · exact region7 i (by omega) b7 j h
  exact region8 i (by omega) i.isLt j h
end Orth.Five

