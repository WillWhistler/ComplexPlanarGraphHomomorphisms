module

public import SymPlGH.Problem.Twin.TwinMeasure

/-!
# Twin classes of a nondegenerate Kronecker interaction

For reduced symmetric factors with no zero rows, a product row is
proportional to another product row only when both factor colours
agree. The tensor therefore has exactly the product number of twin
classes. A factor of at least two colours gives a strict class-count
descent when cancelled. The zero-row hypothesis is explicit: without
it, different product colours can become the same zero row.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {m n : ℕ}

/-- The Kronecker product of two symmetric interactions, on the product of their colour sets. -/
def tensorInteraction
    (A : SymmetricInteraction K m)
    (B : SymmetricInteraction K n) :
    SymmetricInteraction K (m * n) where
  table x y :=
    let px := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).symm x
    let py := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).symm y
    A.table px.1 py.1 * B.table px.2 py.2
  symmetric x y := by
    simp only
    rw [A.symmetric, B.symmetric]

end SymPlGH.GHStatement
