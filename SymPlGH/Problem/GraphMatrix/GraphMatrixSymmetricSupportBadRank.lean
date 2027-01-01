module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportComponent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRectangularRankMinor

/-!
# Bad rank on a connected symmetric support component

A rank-two rectangular block in the doubled support of a symmetric
field matrix yields rank at least two on its one-copy principal support
component. If that component is bipartite, the two doubled shores are
disjoint and an anti-diagonal four-by-four submatrix has rank four.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open Matrix

/-- The principal matrix on the selected connected one-copy support
component. Isolated zero states form their own principal components. -/
noncomputable def symmetricPrincipalSupportMatrix
    {d : ℕ} {K : Type*} [Field K]
    (B : Fin d → Fin d → K) (root : Fin d) :
    Matrix (symmetricSupportComponent B root)
      (symmetricSupportComponent B root) K :=
  fun i j => B i.val j.val

end SymPlGH.Problem.GraphMatrix
