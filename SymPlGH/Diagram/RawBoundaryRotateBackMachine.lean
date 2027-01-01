module

public import SymPlGH.Diagram.RawBoundaryReverseComplexity
public import SymPlGH.Diagram.RawBoundaryReverseSize
public import SymPlGH.Diagram.RawBoundaryRotateMachine
public import SymPlGH.Diagram.RawBoundaryRotateSize

/-!
# Costed backward boundary rotation on raw shape records

Reversing the boundary order conjugates the forward cyclic
rotation into the backward shift. The composition uses three complete
standard-TM2 record programs.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity.Structured

/-- The total raw backward shift, defined on malformed records too. -/
def rotateBoundaryBack (code : RawShapeCode) : RawShapeCode :=
  code.reverseBoundary.rotateBoundary.reverseBoundary

noncomputable def reverseBoundaryProgram :
    Program RawShapeCode RawShapeCode bitEncoding bitEncoding where
  run := reverseBoundary
  outputSize := reverseBoundary_polynomialOutputSize
  polytime := reverseBoundary_polytime

/-- Exact standard-TM2 program for the total raw backward shift. -/
noncomputable def rotateBoundaryBackProgram :
    Program RawShapeCode RawShapeCode bitEncoding bitEncoding :=
  reverseBoundaryProgram.comp
    (rotateBoundaryProgram.comp reverseBoundaryProgram)

/-- The rotate-back program rotates the boundary back. -/
@[simp] theorem rotateBoundaryBackProgram_run (code : RawShapeCode) :
    rotateBoundaryBackProgram.run code = code.rotateBoundaryBack :=
  rfl

end SymPlGH.Diagram.RawShapeCode
