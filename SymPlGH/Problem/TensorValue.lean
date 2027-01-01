module

public import SymPlGH.Problem.TensorMeasure
public import SymPlGH.Problem.Planar.PlanarHomComparison
public import PlanarHom.Tensor

/-!
# Exact GH tensor value on plane multigraphs

A tensor interaction over one fixed field evaluates as the product of
its two factors on the same input graph. The factorization uses every
edge occurrence and every vertex, including loops and isolates. It
does not assert a costed division or oracle reduction.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The presentation with interaction `B` over the same field. -/
noncomputable abbrev secondFactorPresentation
    {m n : ℕ} (P : Presentation m)
    (B : SymmetricInteraction P.field.K n) :
    Presentation n where
  field := P.field
  interaction := B

end SymPlGH.GHStatement
