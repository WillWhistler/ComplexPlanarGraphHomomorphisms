module

public import SymPlGH.Statement.Defs

/-!
# Nullary factors in an official Holant instance

Rows with no ports are absent from the dart rotation system. Their
weights are exact scalar factors independent of edge assignments.
Separating them retains arbitrary zero-arity tables and also works
when the domain size or edge count is zero.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- The scalar of a zero-port row, including the usual malformed-label
and arity checks. -/
def nullaryRowValue {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d)) (row : Row e) : K :=
  if hlabel : row.label < side.length then
    let signature := side.get ⟨row.label, hlabel⟩
    if hzero : signature.arity = 0 then
      signature.table (fun port => Fin.elim0 (Fin.cast hzero port))
    else 0
  else 0

/-- Rows with no physical darts. -/
def nullaryRows {e : ℕ} (rows : List (Row e)) :
    List (Row e) :=
  rows.filter (fun row => row.ports = [])

/-- Exact product of zero-port row scalars on both shores. -/
def RawCode.nullaryFactor
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode) : K :=
  ((nullaryRows code.left).map
      (nullaryRowValue palette.left)).prod *
    ((nullaryRows code.right).map
      (nullaryRowValue palette.right)).prod

end SymPlGH.Statement
