module

public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Codes.ConjAct
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Record.CarriedHeadsLetterTwo
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarriedMask
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The cut of a centre point is the sum of the head pin blocks it meets (Lemma 15.17)

Lemma 15.17 (the legs of `J` act at the matching cut), Lemma 15.17 (the turned action of a copy
of the centre is the multiplication by its block unit), Lemma 15.17 (the block units act as orthogonal projections).

For orthogonal self-adjoint idempotent blocks `Q_p` with `Σ_p Q_p = 1`, the pin support `M(N) = Σ_(p : Q_p N ≠ 0) Q_p`
of a matrix `N` is a self-adjoint idempotent with `M(N) N = N` (`cutPinSupport_herm`, `cutPinSupport_idem`,
`cutPinSupport_mul_self`), and beside the identity it commutes with every matrix commuting with each `Q_p ⊗ 1`
(`cutPinSupport_kron_comm`). A matrix commuting with `c ⊗ 1` keeps its products with `N ⊗ 1` fixed by `M(N) ⊗ 1`
(`kron_cut_fix`).

At the cell the blocks are the head pin blocks (`Q_p` on `l(L, −1)`, `Ūᴴ Q_p Ū` on `l(R, 1)`): they sum to the
identity (`headPinBlock_sum`) and, beside the identity, commute with the action of the legs of every actual chart
landing in the cut (`headPinBlock_comm_cellLegsAct`), so with its middle actions (`kron_comm_middleAction`). The carried
head block is on the second letter, so it commutes with them as well (`carriedHeads_comm_first`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

section PinSupport

variable {Pn n W : Type} [Fintype Pn] [DecidableEq Pn] [Fintype n] [DecidableEq n] [Fintype W] [DecidableEq W]

end PinSupport

section Middle

variable {X H Y : Type} [Fintype X] [Fintype H] [Fintype Y] [DecidableEq Y]

end Middle

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.AlphY

variable {H : Detectors.Alpha.AWords (LObjY)}

/-- **The head pin blocks of one head letter sum to the identity.** -/
theorem headPinBlock_sum (j : Fin 2) : ∑ p, headPinBlock Y j p = 1 := by
  have h0 : ∑ p, cellWvPinBlock Y (cellPairPt S) p = 1 := (cellWvB_magic Y).rowSum (cellPairPt S)
  match j with
  | 0 => exact h0
  | 1 =>
    have hU := srcMat_unitary Y.M (Charged.keptGradeOf period (Charged.chargeOf period
      (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
    show ∑ p, (rightHeadSrc (D := D) (period := period))ᴴ * cellWvPinBlock Y (cellPairPt S) p *
      rightHeadSrc (D := D) (period := period) = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, h0, Matrix.mul_one]
    exact mul_eq_one_comm.mp hU

end RNatCell

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.HLn_HRn Notation.PassJ_Fh

end SymPlGH.Evaluation.Odd.Record
