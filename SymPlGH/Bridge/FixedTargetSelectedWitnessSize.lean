module

public import SymPlGH.Core.PositiveMatrixWordCoordinateHeight
public import SymPlGH.Core.BoundedMonomialFeatures
public import SymPlGH.Bridge.Compact.CompactWitnessCramerPolynomial
public import SymPlGH.Problem.PresentationMatrixEncodingBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cramer height for a fixed target matrix

The selected sample/pivot block comes from one original tested square,
but the target pivot values come from a separately fixed matrix. This
distinction matters: a target value need not be a minor quotient of
the tested square. Its height is instead bounded directly by the
fixed-matrix feature theorem. The result below is polynomial in the
combined original-square word and feature degree.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open scoped Matrix

end SymPlGH.Bridge
