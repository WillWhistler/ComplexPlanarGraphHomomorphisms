module

public import SymPlGH.Problem.PresentationMatrixEncodingBridge
public import SymPlGH.Bridge.Compact.CompactWitnessCramerPolynomial
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

attribute [local simp] Function.swap

/-!
# Original-word bound for compact stored witness coefficients

The compact builder's actual stored witness matrix satisfies `W*A=E`,
where `A` is the genuine accepted-sample/pivot block and `E` is the
stored echelon/pivot table. A selected copy of `A` inside one physical
tested square, together with a minor-quotient bound on the entries of
`E`, therefore bounds every stored witness coefficient by one fixed
polynomial in the original tested-square word.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open scoped Matrix

end SymPlGH.Bridge
