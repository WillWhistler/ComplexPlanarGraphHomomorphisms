module

public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagTransports
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCastSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The middle actions are supported on the copied relative unit (Lemma 15.17)

Lemma 15.17 (the action at the matching corner, the copied pin).

Let the coordinates of the opened word of a code be pairs `(t, v)` of a pin and a word coordinate, let the actions of
the coordinates vanish off the pin `o` and let a matrix `P` of the code satisfy `E P = Π_o E` for the embedding `E` of
the code (`Π_o` the cut to the pin `o`, the relation `relLeft` of the relative unit at `o`). Then the middle actions are
supported on `P`: `Q_k = Σ_ℓ P_(ℓ k) Q_ℓ` (`middleAction_eq_sum_of_pinSupport`), the premise `hQP` of
`headCut_mul_pointTheta_row`. At the cell the scaled action of the comparison codes by the legs of a chart vanishes
off the copied point pair at both fused letters (`cellLegsAct_offPin`, from `cellPinAct_of_legSupport`), so its middle
actions are supported on any `P` with `E P = Π_(t₀) E` (`cellLegs_middle_rowSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

variable {T V H Y₁ Y₂ : Type} [Fintype T] [DecidableEq T] [Fintype V] [Fintype H] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

/-- The blocks of the passage of the pins through `Wᵛ` on `Fin q` are those of the passage through the letter. -/
private theorem cellWvPinBlock_eq' (t s : oneSlotPt S) :
    cellWvPinBlock Y t s =
      passageBlock (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))) t s := by
  ext i j
  have h := congrFun (congrFun (cellPairPassMat_letter Y true) ((cellWireLetterEquiv Y true).symm i, t))
    (s, (cellWireLetterEquiv Y true).symm j)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
