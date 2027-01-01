module

public import SymPlGH.Problem.BooleanQProgram
public import SymPlGH.Problem.TensorValue

/-!
# Rational GH interactions in a fixed exact field

Entrywise rational inclusion commutes with the finite graph sum. The
input graph is unchanged; the target presentation determines the exact
answer encoding.
-/

@[expose] public section

namespace SymPlGH.GHStatement

set_option backward.isDefEq.respectTransparency false

open PlanarCounting.Statement
open scoped Classical BigOperators

noncomputable section

/-- The entrywise rational image of a symmetric interaction. -/
def rationalInteractionInField
    (F : ExactFieldPresentation) {q : ℕ}
    (B : SymmetricInteraction ℚ q) :
    SymmetricInteraction F.K q where
  table i j := (algebraMap ℚ F.K) (B.table i j)
  symmetric i j := congrArg (algebraMap ℚ F.K) (B.symmetric i j)

/-- The same rational matrix over another fixed exact presentation. -/
abbrev rationalPresentationInField
    (F : ExactFieldPresentation) {q : ℕ}
    (B : SymmetricInteraction ℚ q) : Presentation q where
  field := F
  interaction := rationalInteractionInField F B

end
end SymPlGH.GHStatement
