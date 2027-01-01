module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedLeftCopyCorollas
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedRightUnaryCorolla

/-!
# The four-weight menu from named CSP source rows

Left EQ₁ and EQ₂ rows are the free copy resources of the planar CSP
presentation. Three named right unary rows give Cai–Fu's weights.
Their actual corollas and equality turns supply the physical unary
menu consumed by the compatible binary-core theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- One named right unary with an exact nonzero projective table. -/
structure CaiFuNamedRightProjectiveUnary
    (P : Presentation 2) (weight : P.K) where
  label : Fin P.palette.right.length
  arityEq : (P.palette.right.get label).arity = 1
  scalar : P.K
  scalar_ne_zero : scalar ≠ 0
  table : ∀ state : Fin 2,
    (P.palette.right.get label).table
      (![state] ∘ Fin.cast arityEq) =
        scalar * (if state = 0 then 1 else weight)

/-- The boundary of a named right projective unary. -/
def CaiFuNamedRightProjectiveUnary.boundary
    {P : Presentation 2} {weight : P.K}
    (resource : CaiFuNamedRightProjectiveUnary P weight) :
    PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false) :=
  caiFuNamedRightUnaryBoundary P resource.label
    resource.arityEq

/-- A named right projective unary resource has value its scalar times the given unary weight. -/
theorem CaiFuNamedRightProjectiveUnary.boundary_table
    {P : Presentation 2} {weight : P.K}
    (resource : CaiFuNamedRightProjectiveUnary P weight)
    (state : Fin 2) :
    resource.boundary.sourceValue ![state] =
      resource.scalar *
        (if state = 0 then 1 else weight) := by
  exact caiFuNamedRightUnaryBoundary_projective
    P resource.label resource.arityEq
    resource.scalar weight resource.table state

end SymPlGH.Bridge
