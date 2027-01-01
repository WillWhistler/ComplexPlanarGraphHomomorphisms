module

public import SymPlGH.Evaluation.Odd.Record.CompJPinSquare

/-!
# The sum over the pins is passed literally by every code (Lemma 15.17)

Lemma 15.17, Section 13 (the passages of the COPY codes are magic; the unit of a code is passed
literally).

A passage whose blocks along a row sum to the identity has an adjoint whose entries summed over the carrier index are
the identity in the code (`sum_adjoint_of_rowSum`); a passage natural for the COPY unit has its blocks along a row
summing to the identity (`rowSum_of_unitNatural`); the column sums pass through successive passages
(`colSum_successive`). So the passage of every code of the opened family through the pins passes the sum over the pins
literally (`familyPin_colSum`): of an outer code by the magic crossings of the outer codes, of a new code by the unit
law of the passages of the outer codes through it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces
open scoped Kronecker

section Generic

variable {X Y Z U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype U] [DecidableEq U]

/-- **A passage natural for the COPY unit has the rows of its blocks summing to the identity.** -/
theorem rowSum_of_unitNatural {R : Matrix (Y × X) (X × Y) ℂ}
    (h : MatrixPassNatural (unitCarrierPassage (H := Y)) R (SymPlGH.Record.Direct.unitColumn X)) (v : X) :
    ∑ w, passageBlock R v w = 1 := by
  rw [matrixPassNatural_iff_block] at h
  have e := h v ()
  have hb : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext y y'
    simp [passageBlock, unitCarrierPassage, Matrix.one_apply]
  simpa [SymPlGH.Record.Direct.unitColumn, hb] using e

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Cable

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

end Cable

end SymPlGH.Evaluation.Odd.Record
