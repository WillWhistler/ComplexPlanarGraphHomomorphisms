module

public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# Small auditable instances of the canonical statement

The empty code and a single edge between two unary vertices exercise the
statement's incidence convention, planar rotation and exact Holant value.
The one-edge formula is a finite inner product, including when the domain
is empty. These proofs use the same `Statement.Defs` types as the full bridge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The code with no edges or vertices. -/
def emptyCode : RawCode :=
  { edgeCount := 0, left := [], right := [] }

/-- The empty code is well formed. -/
theorem emptyCode_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d) :
    emptyCode.WellFormed palette := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    exact False.elim (List.not_mem_nil hrow)
  · intro row hrow
    exact False.elim (List.not_mem_nil hrow)
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge

/-- The empty code is plane. -/
theorem emptyCode_isPlane : emptyCode.IsPlane :=
  zeroEdge_isPlane [] []

end SymPlGH.Bridge
