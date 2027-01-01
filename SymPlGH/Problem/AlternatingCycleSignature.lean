module

public import SymPlGH.Problem.AlternatingCycleGeometry

/-!
# Signature of each bundled alternating cycle

Series contraction gives a matrix power of the two bundle
interactions. The closing edge multiplies the path signature
entry by entry. The formula uses the original physical colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.AlternatingPhasePath

open PlanarHom PlanarHom.TwoTerminal

variable {C K : Type} [Fintype C] [CommSemiring K]
  {period : ℕ}

/-- Contract all private colours of the alternating path. -/
def pathValue (path : AlternatingPhasePath period) (M : Matrix C C K) :
    Matrix C C K :=
  letI := path.privateFinite
  letI := path.edgeFinite
  path.graph.signature M (fun _ => 1)

/-- Prepending a positive step multiplies the path value on the left by the entrywise `(period -
    1)`-th power of the matrix times the matrix. -/
@[simp] theorem pathValue_prepend (positive : 0 < period) (path : AlternatingPhasePath period)
    (M : Matrix C C K) :
    (path.prepend positive).pathValue M =
      (M.map (· ^ (period - 1)) * M) * path.pathValue M := by
  let _ : Fintype path.Private := path.privateFinite
  let _ : Fintype path.Edges := path.edgeFinite
  change (((TwoTerminal.parallelEdges (period - 1)).series
    (TwoTerminal.parallelEdges 1)).series path.graph).signature M (fun _ => 1) = _
  simp only [signature_series_one, signature_parallelEdges, pow_one]
  rfl

end SymPlGH.TwoSorted.AlternatingPhasePath
