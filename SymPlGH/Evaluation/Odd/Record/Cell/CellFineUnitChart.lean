module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineMulRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartHm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartCollapse
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWUnitRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized fine host carries the unit of the fine host to the unit of the wire twin (Lemmas 15.16 and 15.17)

Lemma 15.16 (`G` is an algebra isomorphism from the fine host with the unit `η ⊗ η`; the realized units, cut by the
position), Lemma 15.17 (the split `m_C^* η_C` of the unit of `C` at the middle).

* `fineUnit_corner`: the corner map of the fine host carries its unit to the units of the two probes cut by their
  corners.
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
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.BBY Notation.JFDY_OActY_etc Notation.PBY
  Notation.JRY Notation.dRY_dLY Notation.tauY_cpLY_etc Notation.FUnitY_2

open scoped Notation.F'Y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
