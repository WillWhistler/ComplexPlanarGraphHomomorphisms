module

public import SymPlGH.Problem.Four.FourPortSpinSectorForms
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardMatchgateIdentities
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuConsumerClassification

/-!
# The Boolean hardness source for a four-port defect

The eight even Walsh entries give one literal ordered matchgate
identity. A nonzero defect violates it. An Ising binary with a
nonzero non-fourth-root off-diagonal ratio excludes the product
and affine cases of the planar Boolean CSP dichotomy.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities binaryToggleAt)
open scoped BigOperators

private def firstOdd : Fin 4 → Fin 2 := ![1,0,0,0]
private def firstIndex : Fin 4 → Fin 8 := ![0,6,5,4]
private def secondIndex : Fin 4 → Fin 8 := ![7,1,2,3]

end SymPlGH.SheetSelector
