module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartRead
public import SymPlGH.Evaluation.Odd.Record.RangeActualTwist
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreTwistActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorInputs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine product on the fine host letter is actual (Lemma 15.16)

Section 15 (an opened map is actual when it is a composite of openings of actual maps natural for the
passages of the reference), Lemma 15.16 (the fine host
`C = D_R ⊗_τ D_L`).

The opened product of the fine host is the twisted product of the opened products of `D_R` and `D_L` through the opened
mixed exchange (`cellFineMul_eq_twist`). The opened mixed exchange and the two opened products are range-actual
(`JointBase.rangeActual_shoreTwist`, `rangeActual_cAmulR`, `rangeActual_cAmul`), and so is the middle exchange through a
range-actual map (`RangeActual.twist`). So the opened product of the fine host is range-actual, and its transport to
the fine host letter `fineMulW` is a supported actual map (`fineMulW_actual`).
-/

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
  Notation.GY_rY_etc Notation.PJY Notation.FMulY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
