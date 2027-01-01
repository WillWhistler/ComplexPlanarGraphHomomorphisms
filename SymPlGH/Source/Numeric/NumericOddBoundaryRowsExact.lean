module

public import SymPlGH.Source.Numeric.NumericOddBoundaryRowsProgram
public import SymPlGH.Source.ShapeOddBoundaryNumbering
public import Mathlib.Data.List.Nodup
public import SymPlGH.Encoding.Table

/-!
# Exact read of the printed odd boundary rows

The old incidence list provides the vertex scan bound. The added edge
at an odd row is numbered by its position among the printed odd rows.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.IncidenceOrdering

open SymPlGH.Source SymPlGH.Complexity.Structured

variable {v e : ℕ} {G : MultiGraph (Fin v) (Fin e)} (ordering : G.IncidenceOrdering)

/-- Erase the edge-index proofs from one ordered incident row. -/
def numericIncidenceRow (x : Fin v) : NumericIncidenceRow :=
  List.ofFn fun i : Fin (ordering.degree x) =>
    let d := (ordering.atVertex x i).val
    (d.1.val,d.2)

/-- The original incidence lists in vertex order. -/
def numericIncidenceRows : List NumericIncidenceRow :=
  List.ofFn ordering.numericIncidenceRow

/-- Each numeric incidence row has the vertex degree as length. -/
@[simp] theorem numericIncidenceRow_length (x : Fin v) :
    (ordering.numericIncidenceRow x).length = ordering.degree x :=
  List.length_ofFn

end PlanarHom.MultiGraph.IncidenceOrdering
