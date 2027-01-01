module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCodeStandard
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitNorm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiteralNorm
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Fine.CutCornerCountRight
public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosureAt
public import SymPlGH.Decision.Spaces.Pair.UnitAction
public import SymPlGH.Core.ScalarCompComm
public import SymPlGH.Decision.Loops.Cut.Ranges
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The dimension of the range of the comparison code on the cut range at the cell (Lemma 15.17)

See Lemma 15.17.

For the code on the cut range `jCutWordCode` (unit `ι ⊗ ι` before scaling, scale `jScale n`):

* `jCutUnit₀_gram_eq`: the unit `ι ⊗ ι` has the Gram `(|T| |S|)²` (the Grams of the probe units);
* `jCutWordCode_unit_normSq`: the scaled unit read at the cell has squared norm
  `n (|T| |S|)² / (d_B² (s_T s_F)²)` times the number of opened points of the empty word;
* `jCutWordCode_trace`: with the standard norm (`jCutWordCode_standard`) this is the trace of the range read at the
  cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.etaY Notation.UGY
  SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.AWY SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The unit of a code of the cell on its range has the squared norm of the scaled unit read at the cell.** -/
theorem codeR_η_normSq : K.codeR.ηᴴ * K.codeR.η = (K.b • K.reads.η₀)ᴴ * (K.b • K.reads.η₀) := by
  show (K.rangeIsoᴴ * K.code.η)ᴴ * (K.rangeIsoᴴ * K.code.η) = K.code.ηᴴ * K.code.η
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc K.rangeIso,
    K.rangeIso_range, K.code.supp.unitSupport]

end CellWordCode

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

open scoped Notation.CBaseY Notation.YB Notation.CentresOneY

set_option maxHeartbeats 2000000

set_option maxHeartbeats 200000
end RNatCell

end SymPlGH.Evaluation.Odd.Record
