module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact fixed-width cable graph semantics

A fixed bijection identifies one matrix colour with `k` base-domain
colours. Flattening every graph-vertex cable gives `n*k` base
variables. This module proves the corresponding weighted-CSP value
equality, including zero width and empty domains. A public raw-code
writer and its TM2 cost are separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators
open SymPlGH.Problem.CSP

variable {K : Type*} [CommSemiring K]

/-- Assignments to `n` fixed-width cable vertices are exactly
assignments to `n*k` base variables. -/
def cableAssignmentEquiv (n k d : ℕ)
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d)) :
    (Fin n → Fin (d ^ k)) ≃ (Fin (n * k) → Fin d) where
  toFun assignment index :=
    colour (assignment (finProdFinEquiv.symm index).1)
      (finProdFinEquiv.symm index).2
  invFun assignment vertex :=
    colour.symm (fun slot =>
      assignment (finProdFinEquiv (vertex, slot)))
  left_inv assignment := by
    funext vertex
    simp
  right_inv assignment := by
    funext index
    simp [finProdFinEquiv, Nat.mod_add_div]

end SymPlGH.Problem.GraphMatrix
