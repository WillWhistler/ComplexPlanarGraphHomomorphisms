module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapNumericIncidence
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacementIndex

/-! Exact physical local edge readout in the global capped-block order. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity

/-- The first two local slots are exposed terminals; every tagged
internal slot starts exactly two positions later. -/
theorem xzzFig3SBlockVertexIndex_internalOffset (n : ℕ)
    (inside : XZZCapInternal (XZZFig3MainInternal n)) :
    (xzzFig3SBlockVertexIndex n (.inr inside)).val =
      2 + (xzzFig3SBlockInternalIndex n inside).val := by
  rfl

/-- Each edge of the capped main code is stored at its block edge index as the pair of block vertex
    indices of its source and target. -/
theorem xzzFig3CapNumericCode_edgeReadout (n : ℕ)
    (e : XZZCapEdges (XZZFig3MainEdges n)) :
    (xzzCapNumericGraphCode (xzzFig3MainNumericCode n)).edges[
      (xzzFig3SBlockEdgeIndex n e).val]? =
      some ((xzzFig3SBlockVertexIndex n ((xzzFig3SBlock n).src e)).val,
        (xzzFig3SBlockVertexIndex n ((xzzFig3SBlock n).dst e)).val) := by
  rw [xzzFig3CapNumericCode_eq_semantic]
  simp only [xzzFourCapNumericSemanticCode, List.getElem?_ofFn]
  have hindex :
      (xzzFourCapNumericEdgeIndex (xzzFig3MainEdgeIndex n) e).val =
        (xzzFig3SBlockEdgeIndex n e).val :=
    xzzFig3CapNumericEdgeIndex_val n e
  have hlt : (xzzFig3SBlockEdgeIndex n e).val < (19 + 18 * n) + 6 := by
    have := (xzzFig3SBlockEdgeIndex n e).isLt
    omega
  have hedge :
      (xzzFourCapNumericEdgeIndex (xzzFig3MainEdgeIndex n)).symm
        ⟨(xzzFig3SBlockEdgeIndex n e).val, hlt⟩ = e := by
    apply (xzzFourCapNumericEdgeIndex (xzzFig3MainEdgeIndex n)).injective
    apply Fin.ext
    simp [hindex]
  simp only [dite_eq_left hlt]
  rw [hedge]
  simp only [xzzFig3SBlock, xzzFig3CapNumericVertexIndex_val]

end SymPlGH.Bridge
