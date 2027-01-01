module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairEdgeRowCount
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairChordSites

/-!
# Parity comparison for an adjacent f-row pair

The pair chord's two new forced-one edges change the parity of the
two left rows incident to a selected adjacent right pair. Reindexing
the two original right-edge bits gives the identical left product.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators

/-- The first row of the adjacent pair chord sites is the left site of the first right port. -/
theorem caiFuAdjacentPairChordSites_firstRow
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : RowPort base.right)
    (hdifferent :
      (caiFuLeftSiteOfRight base hleft first).1 ≠
        (caiFuLeftSiteOfRight base hleft second).1) :
    (caiFuAdjacentPairChordSites base hleft first second
      hdifferent).firstRow =
        (caiFuLeftSiteOfRight base hleft first).1 := by
  have hrow (site : RowPort base.left) :
      ((rotateRowPorts base.left).symm site).1 = site.1 := by
    rcases site with ⟨row, port⟩
    rfl
  change ((rotateRowPorts base.left).symm
    (caiFuLeftSiteOfRight base hleft first)).1 =
      (caiFuLeftSiteOfRight base hleft first).1
  exact hrow _

/-- The second row of the adjacent pair chord sites is the left site of the second right port. -/
theorem caiFuAdjacentPairChordSites_secondRow
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : RowPort base.right)
    (hdifferent :
      (caiFuLeftSiteOfRight base hleft first).1 ≠
        (caiFuLeftSiteOfRight base hleft second).1) :
    (caiFuAdjacentPairChordSites base hleft first second
      hdifferent).secondRow =
        (caiFuLeftSiteOfRight base hleft second).1 := by
  rfl

end SymPlGH.Bridge
