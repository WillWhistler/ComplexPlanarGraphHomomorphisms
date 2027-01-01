module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSupportBlocks
public import SymPlGH.Problem.InvariantGramMarginalNormalization
public import SymPlGH.Problem.InvariantGramCSP
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Logic.Relation
public import Mathlib
public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelStructured
public import SymPlGH.Core.FieldSubgroupValueChange
public import Mathlib.GroupTheory.FiniteAbelian.Basic

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Group

/-!
# Coset factor for invariant graph matrices

For a matrix invariant under simultaneous left translation, every
support block indexed by a left coset has the same exact connected
graph value. The full value is the number of cosets times the value
of the identity block, including connected singleton graphs.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical

variable {G K : Type*} [Group G] [Fintype G]
  [Field K] {d n : ℕ}

/-- The colour permutation induced by a left group translation and
a fixed numbering of the finite group. -/
def leftTranslateColours (e : Fin d ≃ G) (g : G) :
    Fin d ≃ Fin d where
  toFun i := e.symm (g * e i)
  invFun i := e.symm (g⁻¹ * e i)
  left_inv i := by
    simp
  right_inv i := by
    simp

omit [Fintype G] in
/-- Left translation of colours multiplies the group label by `g`. -/
@[simp] theorem leftTranslateColours_apply
    (e : Fin d ≃ G) (g : G) (i : Fin d) :
    e (leftTranslateColours e g i) = g * e i := by
  simp [leftTranslateColours]

end SymPlGH.Problem.GraphMatrix
