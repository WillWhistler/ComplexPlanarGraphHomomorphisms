module

public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# The COPY of the strand at a passage of a code

Section 14 (its physical blocks `(C_(g,a)(x, y))_(g,a)` at fixed `x, y` form a magic
unitary in `(x, y)`. So `c_Q` is a passage natural for the COPY of `Q` and of `A`), Sections 13 and 14.

The passage `E` of a code through a strand is natural for the COPY of the strand when it is the adjoint of a passage
`O` of the strand through the code whose blocks are those of a COPY-natural passage: the blocks of `E` read with the
strand as the code are the adjoints of the blocks of `O` (`passageBlock_secondProbeExchange_adjoint`), so their
products are the column products of `O` (`copyRight_of_adjointBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition
open scoped Matrix

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- The blocks of the adjoint of a passage, read with the strand as the code. -/
theorem passageBlock_secondProbeExchange_adjoint (O : Matrix (A × I) (I × A) ℂ) (k b : I) :
    passageBlock (secondProbeExchange Oᴴ) k b = (passageBlock O b k)ᴴ := by
  ext y z
  simp [passageBlock, secondProbeExchange, Matrix.conjTranspose_apply]

/-- **The strand COPY of the adjoint of a COPY-natural passage** (Sections 14 and 13): if the passage `O` of a
strand through a code has hermitian blocks with the column products of a COPY-natural passage, the adjoint `Oᴴ`, a
passage of the code through the strand, is natural for the COPY of the strand. -/
theorem copyRight_of_adjointBlocks (O : Matrix (A × I) (I × A) ℂ) (blocks : CheckerboardBlockProjections O) :
    MatrixPassNatural (successiveCablePassage (secondProbeExchange Oᴴ) (secondProbeExchange Oᴴ))
      (secondProbeExchange Oᴴ) (coordinateCopy (C := I))ᴴ := by
  apply (matrixPassNatural_copyProduct_iff _).mpr
  intro k b c
  rw [passageBlock_secondProbeExchange_adjoint, passageBlock_secondProbeExchange_adjoint,
    (blocks.hermitian b k).eq, (blocks.hermitian c k).eq, blocks.columnProduct k b c]

end SymPlGH.Even.Support
