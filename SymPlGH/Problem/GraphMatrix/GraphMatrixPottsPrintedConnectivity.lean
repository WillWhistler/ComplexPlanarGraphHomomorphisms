module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColouringHardSource
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionIncidence

/-!
# Connectivity of the printed canonical Potts graph

The plane-map's rotation steps remain at one canonical graph vertex.
Its pairing steps cross one stored graph edge, possibly in the reverse
orientation chosen by the smaller-dart representative. Therefore
map connectedness descends to `GraphMatrix.EdgeConnected`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Source
open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Bridge
open scoped Classical

private theorem edgesOfCode_ofEdges
    {n : ℕ} (edges : List (Fin n × Fin n)) :
    edgesOfCode (ofEdges n edges) = edges := by
  apply List.ext_getElem
  · rw [edgesOfCode_length]
    simp [ofEdges]
  · intro i hi hj
    simp [edgesOfCode, ofEdges, CSP.RawInstance.variableAt,
      CSP.RawInstance.constraintAt, Encoding.Table.entry,
      Encoding.Table.boundedEntry]
    rfl

end SymPlGH.Problem.GraphMatrix
