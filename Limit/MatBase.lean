import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Orth.Asy
abbrev M (F : Type) := Matrix (Fin 2) (Fin 2) F
variable {F : Type} [Field F]

structure Data (F : Type) [Field F] where
  A : Fin 3 → M F
  K : Fin 3 → M F
  tr : ∀ i, (A i).trace = 2
  inv : ∀ i, (A i).det ≠ 0
  rel : ∀ i, K i = A i * A (i+1) - 1
  sign : ∀ i, ¬ IsSquare (K i).det
  disc : ∀ i, ¬ IsSquare ((K i).trace ^ 2 - 4 * (K i).det)
  zeroL : ∀ i, (A i * K i).trace = 0
  zeroR : ∀ i, (A (i+1) * K i).trace = 0
  independent : ∀ i (a b : F), A i * A (i+2) ≠ a • (1 : M F) + b • K i

end Orth.Asy
