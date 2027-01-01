module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWSplit
public import SymPlGH.Evaluation.Odd.Chains.PtReadGramSplit
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegFaithful
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapWvWRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftTieGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The legs of the chart of the host letters are faithful on the rows of a code in the ranges of the probes
# See Lemma 15.17.

Lemma 15.17 (the two legs of the chart act on `S`, `Sᵛ` at the matching cut) and Section 15.

Let `χ` be the chart of the host letters on the wire twin `X` of the two probes and `E = ιᴴ ι` the range of the
realization of the two probes in `X`. Its initial projection is `χ χᴴ = p E` with `p` the position acting from the left
(`jHostChartW_comp_adjoint`), read as the identity at the copied point pair `t₀`. So the Gram of `χ` at `t₀` is the
reading of `E` there, and a matrix `R` on the coordinates of `X X` whose rows at `t₀` lie in the ranges of the probes on
both letters, `R(t₀, (a, b)) = Σ E(a, a'') E(b, b'') R(t₀, (a'', b''))` (as the isometry of the range of a code on the
word of two host letters), has both legs' rows fixed by the Gram (`jHostChartW_gram_rows_right`, `_left`). Hence the
left legs of `χ` are faithful on its second-leg rows (`jHostChartW_legL_faithful`, the left-leg premise) and the
pinched right legs on its block-diagonal first-leg rows (`jHostChartW_supportLeg_faithful`, the right-leg premise).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters Notation.XW Notation.YB Notation.EActY
  Notation.CBaseY Notation.probeInclY_probeRangeY

/-- The probe inclusion is actual. -/
theorem probeInclY_actual : (probeInclY).hom ∈ (EActY).actual :=
  Detectors.Alpha.actual_tensorHom (EActY) ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual

/-- The probe range is actual. -/
theorem probeRangeY_actual : (probeRangeY).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).adjoint_mem (probeInclY_actual Y)) (probeInclY_actual Y)

/-- The left unit insertion of the position of the cell at `XW` is actual. -/
theorem unitLeft_cellPosAW_XW_actual : (unitLeft (cellPosAW Y) (XW)).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
    ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellPosAW_actual Y)) ((EActY).leftUnitor_mem _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
