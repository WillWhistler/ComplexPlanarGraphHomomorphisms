module

public import SymPlGH.Problem.Native.NativeQuotientReturnCompletion
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.OrientedBinaryFrame
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.TypedBoundaryPadding
/-!
# Native Schur pump hardness at odd quotient order

The original shores can have nontrivial twin fibres. A neutral return
descends to a positive spectral return on the class set. Its paid
opposite diamond recovers the class value after a fixed field scalar
correction, including the common multiplicity of the private colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
