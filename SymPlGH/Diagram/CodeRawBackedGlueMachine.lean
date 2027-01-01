module

public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Diagram.RawGlueCorrectness
public import SymPlGH.Diagram.RawGlueMachine

/-!
# Typed pair gluing under the raw-backed encoding

A well-formed dependent shape and two distinct in-range boundary positions
have the same input bytes as the corresponding raw shape and two binary
indices.  Raw pair gluing produces precisely the raw tables of dependent
pair gluing, so the complete finite raw machine transfers to the typed
operation without a representation conversion.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Valid dependent shape and distinct named boundary positions. -/
structure ValidPairGlueInput where
  code : ShapeCode
  wellFormed : code.WellFormed
  first : Fin code.boundaryCount
  second : Fin code.boundaryCount
  distinct : first ≠ second

end SymPlGH.Diagram.ShapeCode
