module

public import SymPlGH.Problem.Twin.TwinSplitResources

/-!
# Finite-sum semantics of a twin moment package

Each path position carries an original labelled colour. Once the
class-equality edges constrain every position to one quotient class,
the independent labelled-colour sum is exactly the product of the
moments in the package. The ordered degree list retains the parity
data needed by the planar loop construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical

/-- The package degrees in their physical path order. -/
def TwinMomentPackage.degrees (package : TwinMomentPackage) : List ℕ :=
  package.evenDegrees ++ [package.oddDegree]

/-- Degree at a path position, using the displayed nonempty length. -/
def TwinMomentPackage.degreeAt (package : TwinMomentPackage)
    (position : Fin (package.evenDegrees.length + 1)) : ℕ :=
  package.degrees.get
    (Fin.cast (by simp [TwinMomentPackage.degrees]) position)

end SymPlGH.GHStatement
