module

public import SymPlGH.Diagram.RawBoundaryTwoPortAdjacentInsertionMachine
public import SymPlGH.Diagram.RawGlueCorrectness
public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Source.BoundaryTwoPortAdjacentInsertion
public import SymPlGH.Diagram.RawBoundaryRotateBackMachine
public import SymPlGH.Diagram.RawBoundaryReverseCorrectness
public import SymPlGH.Source.BoundaryRotationInverse
/-!
# Costed typed adjacent two-port insertion

The input encoding contains two complete raw-backed shape records. The
well-formedness and boundary-size certificates are checked by its decoder;
they do not contribute zero-cost advice to the machine input.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Certified host and two-port box for first-boundary insertion. -/
structure ValidAdjacentTwoPortInput where
  host : ShapeCode
  box : ShapeCode
  hostWellFormed : host.WellFormed
  boxWellFormed : box.WellFormed
  n : ℕ
  hostCount : host.boundaryCount = n + 1
  boxCount : box.boundaryCount = 2

end SymPlGH.Diagram.ShapeCode
