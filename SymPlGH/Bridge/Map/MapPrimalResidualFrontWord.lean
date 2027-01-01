module

public import SymPlGH.Bridge.Map.MapPrimalChargeWord
public import SymPlGH.Bridge.Map.MapPrimalVertexChildOrder
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWord
public import SymPlGH.Core.Finite.FiniteGroupRootedGauge
public import SymPlGH.Bridge.Map.MapPrimalVertexParentLastRow
public import SymPlGH.Bridge.Map.MapPrimalVertexNumericTour
/-!
# Signed residual words on physical parent-last rows

Before the final parent dart, each selected slot is the outgoing
dart of one child. Its signed residual word is that child's inverse
charge word. A nonselected slot contributes no letters. Hence every
prefix of the physical front row has at most one charge letter per
vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

end SymPlGH.Bridge
