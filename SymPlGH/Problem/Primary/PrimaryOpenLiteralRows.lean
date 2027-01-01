module

public import SymPlGH.Problem.Primary.PrimaryOpenAnchor
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.Ring
/-!
# Exact product of the two anchored primary moment rows

The two retained children contribute one projected table each.
The common scalar includes the original row divisor, the two
support sizes and the fixed Fourier multiplicity scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical BigOperators

/-- A literal factorization in which the given positive powers
retain the specified primary parts. -/
structure PrimaryLiteralRow {K : Type*} [Field K] {m p : ℕ}
    (table : Fin m → Fin p → K) (odd even : ℕ) where
  left : Fin m → K
  right : Fin p → K
  read : ∀ a b, table a b = left a * right b
  oddKept : ∀ a, left a ^ odd = left a
  evenKept : ∀ b, right b ^ even = right b
  oddErase : ∀ b, right b ≠ 0 → right b ^ odd = 1
  evenErase : ∀ a, left a ≠ 0 → left a ^ even = 1

namespace PrimaryLiteralRow

end PrimaryLiteralRow

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q m p modulus odd even : ℕ}
    (D : TwinPhaseCompletionData F l r q q)

namespace PrimaryFourierChild

variable {D} {row column : Fin q ≃ Fin m × Fin p}
    (C : D.PrimaryFourierChild row column modulus even)

end PrimaryFourierChild

variable {row column : Fin q ≃ Fin m × Fin p}
    (A : D.PrimaryFourierChild (row.trans (Equiv.prodComm _ _))
      (column.trans (Equiv.prodComm _ _)) modulus odd)
    (C : D.PrimaryFourierChild row column modulus even)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
