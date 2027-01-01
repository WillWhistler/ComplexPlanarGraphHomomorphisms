module

public import SymPlGH.Bridge.Compact.CompactWitnessCramer
public import SymPlGH.Bridge.ExactMatrixOutputSize
public import SymPlGH.Problem.PresentationPfaffianStateSize

@[expose] public section

attribute [local simp] Function.swap

/-!
# Fixed-field height of Cramer sample coefficients

An accepted-row pivot block is input-sized. If its entries and a
witnessed pivot-value row have one common field-bit bound, then every
sample coefficient obtained from that block has a bound obtained by
one determinant numerator, one determinant denominator, and one
fixed-presentation division. The formula below is uniform in the
matrix dimension; a later compact-builder certificate must provide
the common entry bound from the original tested square.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open scoped Matrix

end SymPlGH.Bridge
