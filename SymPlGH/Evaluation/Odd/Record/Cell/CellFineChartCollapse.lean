module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the tensor square of the realized fine host at the copied point pair (Lemma 15.17)

Lemma 15.17 (the reading at the last two slots).

The realized fine host `F' = F ι_X` on the wire twin is actual and fixed by the position of the cell on either side of
its target (`fineChartReal_lact`, `fineChartReal_ract`), so the reading of `F' ⊗ F'` at the copied point pair is the
Kronecker product of the readings of `F'` (`fineChartReal_tensor_read`, from `cellRead_tensor_collapse`).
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

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y

/-- **The realized fine host on the wire twin is actual.** -/
theorem fineChartReal_actual : (fineChartWord Y ≫ (AlphY).rincl XW) ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).comp_mem (fineCornerY_actual Y) (probeIncl_actual Y)) ((AlphY).rincl_actual XW)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
