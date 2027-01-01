module

public import SymPlGH.Diagram.CodeRawBackedSize
public import SymPlGH.Diagram.RawVertexExcisionCorrectness
public import SymPlGH.Diagram.RawVertexExcisionSize

/-!
# Typed vertex-excision size under raw-backed encoding

The raw operation and dependent operation have identical tables on valid
shape codes. The raw cubic output-size theorem therefore transfers to valid
dependent vertex excision, with a uniform bound in the shape's encoded length.
This module isolates output-size accounting. The finite TM2 and typed
raw-backed machine endpoints live in the separate machine modules.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- A valid dependent shape together with a vertex selected for excision. -/
structure ValidVertexExcisionInput where
  code : ShapeCode
  wellFormed : code.WellFormed
  removed : Fin code.vertexCount

end SymPlGH.Diagram.ShapeCode
