module

public import SymPlGH.Core.Finite.FiniteGroupCentralizerFrame
/-!
# Controlled-conjugation feedback in a finite group-copy core

The swap-routing word supplies controlled conjugation. Its permutation
matrix has right partial trace equal to the diagonal matrix of centralizer
counts. The result is an exact finite matrix identity. A palette-level use
needs the controlled word and the closure of its wire as actual gadgets.
-/

@[expose] public section

namespace SymPlGH.Core

variable {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]

/-- Matrix of a function on a finite set, with columns indexed by inputs. -/
def finiteFunctionMatrix (f : I → I) : Matrix I I R :=
  fun out input => if out = f input then 1 else 0

omit [Fintype I] in
/-- The matrix of the identity function is the identity. -/
@[simp] theorem finiteFunctionMatrix_id :
    finiteFunctionMatrix (id : I → I) = (1 : Matrix I I R) := by
  ext out input
  simp [finiteFunctionMatrix, Matrix.one_apply]

variable {G : Type} [Group G]

/-- The group-copy controlled-conjugation word `Q⁻¹ L`. -/
def groupCopyConjugate (pair : G × G) : G × G :=
  groupCopyOppositeInverse (groupCopyLeft pair)

/-- The conjugation map sends `(g, h)` to `(g, g h g⁻¹)`. -/
@[simp] theorem groupCopyConjugate_apply (g h : G) :
    groupCopyConjugate (g, h) = (g, g * h * g⁻¹) := by
  simp [groupCopyConjugate, groupCopyOppositeInverse, groupCopyLeft]

variable [Fintype G] [DecidableEq G]

end SymPlGH.Core
