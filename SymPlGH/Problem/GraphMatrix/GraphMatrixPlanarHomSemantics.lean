module

public import PlanarHom.Basic
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP

/-!
# Ordered graph codes and finite multigraph values

The local checked binary-CSP graph code has the same partition sum as
the planar-homomorphism source's finite multigraph semantics. Both
representations retain loops, repeated occurrences and isolated vertices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

universe u

/-- Read each checked binary constraint as one labelled multigraph edge. -/
def Code.toPlanarHomMultiGraph (code : Code) :
    PlanarHom.MultiGraph
      (Fin code.val.variableCount)
      (Fin code.val.constraints.length) where
  src edge := code.val.variableAt code.prop edge
    ⟨0, by simp [binaryFamily]⟩
  dst edge := code.val.variableAt code.prop edge
    ⟨1, by simp [binaryFamily]⟩

end SymPlGH.Problem.GraphMatrix
