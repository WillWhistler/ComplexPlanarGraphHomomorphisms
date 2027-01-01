module

public import SymPlGH.Diagram.CodeRawBackedSize
public import SymPlGH.Diagram.RawGlueFoldCorrectness
public import SymPlGH.Diagram.RawGlueFoldSize

/-!
# Typed interface-fold size under raw-backed encoding

The complete raw interface fold has one polynomial size bound independent of
the number of glued pairs. Literal raw/dependent equality transfers that
bound to proof-carrying typed interface codes. This does not assert a TM2
machine for the fold.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- A valid interface code with its outer and paired-port counts bundled
for uniform size statements. -/
structure ValidInterfaceGlueInput where
  outer : ℕ
  arity : ℕ
  input : InterfaceCode outer arity

end SymPlGH.Diagram.ShapeCode
