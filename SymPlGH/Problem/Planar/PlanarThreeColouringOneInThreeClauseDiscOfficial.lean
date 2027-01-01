module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeClauseDisc
public import SymPlGH.Problem.Planar.PlanarPottsPendantInput
public import SymPlGH.Statement.EncodingSize
public import Mathlib.Tactic
/-!
# Official output interface for an ordered clause-disc insertion

The shape-level insertion is already componentwise planar. An explicit
connectedness proof makes its canonical map a `PlanarPottsInput`. The
official public word then has a quadratic length bound in the original
public map word. This does not construct a TM2 printer; source-paid
output length alone is insufficient for a polynomial-time reduction.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 4096

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

/-- The exact closed map produced by the ordered clause-disc insertion. -/
noncomputable def oneInThreeClauseDiscMap : MapCode :=
  canonicalMap
    (insertOneInThreeClauseDisc presentation hplane clause hdegree)
    (insertOneInThreeClauseDisc_wellFormed
      presentation hplane clause hdegree)

/-- Inserting a clause disc adds 34 darts. -/
theorem oneInThreeClauseDiscMap_dartCount :
    (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).dartCount =
        code.dartCount + 34 :=
  (insertOneInThreeClauseDisc_sizes
    presentation hplane clause hdegree).1

/-- The map with an inserted clause disc is planar. -/
theorem oneInThreeClauseDiscMap_isPlanar :
    (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).IsPlanar :=
  insertOneInThreeClauseDisc_isPlanar
    presentation hplane clause hdegree

/-- The single remaining source condition for this constructed map to
be an official connected planar Potts input is stated explicitly. -/
noncomputable def oneInThreeClauseDiscInput
    (hconnected : (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).Connected) :
    PlanarPottsInput := by
  let output := oneInThreeClauseDiscMap
    presentation hplane clause hdegree
  have hpositive : 0 < output.dartCount := by
    rw [oneInThreeClauseDiscMap_dartCount]
    omega
  exact ⟨output,
    (output.isPlanar_iff_isPlane_of_connected
      hconnected hpositive).1
        (oneInThreeClauseDiscMap_isPlanar
          presentation hplane clause hdegree)⟩

/-- The clause disc input has 34 more darts. -/
@[simp] theorem oneInThreeClauseDiscInput_dartCount
    (hconnected : (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).Connected) :
    (oneInThreeClauseDiscInput
      presentation hplane clause hdegree hconnected).val.dartCount =
        code.dartCount + 34 :=
  oneInThreeClauseDiscMap_dartCount
    presentation hplane clause hdegree

end SymPlGH.Problem
