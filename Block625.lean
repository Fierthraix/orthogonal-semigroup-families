import Data625

/-! Reflected modular arithmetic for 4-by-4 blocks. Each entry uses three bits.
The four inverse blocks are stored row by row as 48-bit words. -/
namespace Orth.Five
open Matrix Function
abbrev I := Fin 4
abbrev K := ZMod 5
abbrev V := I → K
abbrev M := Matrix I I K

def digit (a : ℕ) (r c : I) := (a >>> (3 * (4*r.val + c.val))) % 8
def unpack (a : ℕ) : M := Matrix.of fun i j => (digit a i j : K)
def P (i : Label) : M := unpack (wordP i)
def Q (i : Label) : M := unpack (wordQ i)
def block (i j : Label) (k : ℕ) :=
  (certs i >>> (192*(j.val-i.val-1)+48*k)) % 281474976710656
def entry (a b : ℕ) (r c : I) :=
  digit a r 0 * digit b 0 c + digit a r 1 * digit b 1 c +
  digit a r 2 * digit b 2 c + digit a r 3 * digit b 3 c

def combined (i j : Label) (k : ℕ) (w : Label → ℕ) (r c : I) :=
  (entry (block i j k) (w i) r c + entry (block i j (k+1)) (w j) r c) % 5

abbrev OK (i j : Label) : Prop :=
  ∀ r c : I, combined i j 0 wordP r c = (if r = c then 1 else 0) ∧
    combined i j 0 wordQ r c = 0 ∧ combined i j 2 wordP r c = 0 ∧
    combined i j 2 wordQ r c = (if r = c then 1 else 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem projection : ∀ (i : Label) (r c : I),
    entry (wordP i) (wordP i) r c % 5 = digit (wordP i) r c ∧
    entry (wordQ i) (wordQ i) r c % 5 = digit (wordQ i) r c ∧
    entry (wordP i) (wordQ i) r c % 5 = entry (wordQ i) (wordP i) r c % 5 := by decide +kernel

end Orth.Five

