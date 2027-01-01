module

public import SymPlGH.Bridge.Map.MapNumericVertexCrossingTree
public import SymPlGH.Source.Map.MapModTwoOrbitIncidence

/-!
# Numeric vertices and mod-two orbit indicators

The numeric vertex of a dart is its canonical rotation-orbit
representative. This identifies the boundary of a physical edge with
the two endpoint coordinates used by rooted-tree incidence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.Permutation
open scoped Classical

/-- The numeric vertex of the identifier dart of a numeric vertex is that vertex. -/
theorem numericVertexBefore_identifier
    (code : MapCode) (hwell : code.WellFormed)
    (vertex : NumericMapVertex code) :
    numericVertexBefore code hwell vertex.val = vertex :=
  numericFaceBefore_identifier code.faceDualCode
    (code.faceDualCode_wellFormed hwell) vertex

end SymPlGH.Bridge
