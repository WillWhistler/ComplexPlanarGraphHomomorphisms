module

public import SymPlGH.Statement.FieldArithmeticProgram

/-!
# Fixed-field presentation for a graph-matrix block alphabet

Graph-matrix evaluation uses the presented field but no palette
signature. A support block may have fewer colours than the original
palette, so it uses the same exact field presentation with an empty
palette on its own finite domain. Its value bits remain identical.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Reuse a fixed exact field presentation on another finite graph
alphabet. The empty palette is irrelevant to graph evaluation. -/
noncomputable def Presentation.graphDomain
    {d : ℕ} (P : Presentation d) (h : ℕ) :
    Presentation h where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := { left := [], right := [] }

/-- The graph-domain change preserves the exact rational-coordinate
value encoding literally. -/
@[simp] theorem Presentation.graphDomain_bitEncoding
    {d : ℕ} (P : Presentation d) (h : ℕ) :
    (P.graphDomain h).bitEncoding = P.bitEncoding := rfl

/-- Changing only the graph alphabet preserves the exact algebraic
denotation of every coefficient. -/
@[simp] theorem Presentation.graphDomain_intoQbar
    {d : ℕ} (P : Presentation d) (h : ℕ) :
    (P.graphDomain h).intoQbar = P.intoQbar := rfl

end SymPlGH.Statement
