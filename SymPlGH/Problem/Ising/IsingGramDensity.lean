module

public import SymPlGH.Problem.Ising.IsingProductDiagonalClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# Polynomial continuation of the Fourier Gram tests

First close the table at the middle of the sandwich. The Gram
with a fixed middle is polynomial in the two copies of the outer
matrix. Its product-diagonal test therefore also closes in the
outer variable.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted SymPlGH
open scoped Classical Matrix

variable {X K : Type*} [Fintype X] [Field K]

variable {d : ℕ}

end SymPlGH.IsingProbes
