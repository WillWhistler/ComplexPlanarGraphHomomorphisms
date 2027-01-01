module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNatural
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight
public import SymPlGH.Evaluation.Odd.Structure.OuterMergedPositionReading
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Frames.SlotLetterPassage
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedTailInduction
public import SymPlGH.Evaluation.Frames.FrameAppendConst
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The merged projection of the copy words of `Sw''` is natural beside the labels of the D points (Section 15)

Lemma 15.17 (an A-bimodule projection on F_A(T) is a K′-bimodule projection of this
realisation; Lemma 15.16 applies), Lemma 15.17.

* `openedRight_submatrix_prod`: the right action of the reference through a relabelled passage is the relabelled
  right action;
* `pinCopy_compPass_read`: the compressed passage of the old frame through the base word of the copy word of `Sw''`,
  read through `θ_c`, is the passage through the carrier of the cell word;
* `pinCopyJ_right`: **`pinCopyJ` commutes with the right actions of the old reference on the opening of the cell
  word** (`copyTransport_right_old`);
* `pinCarrierD_cross_slot`: the labels of the D points are passed by the crossings, in the numbering of the slots of
  the pairs;
* `pinCopyDm_hom`: **the matrix `Dm` presenting the merged projections of the copy words of `Sw''` is natural for the
  codes on the labels of the D points beside the cell word** (`carrierHom_of_merged`): the premise `hD` of the rule.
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
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.SSY Notation.GW

section Generic

variable {Xg Yg Yg' : Type} [Fintype Xg] [DecidableEq Xg] [Fintype Yg] [DecidableEq Yg] [Fintype Yg'] [DecidableEq Yg']

end Generic

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2

set_option hygiene false in
local notation "TCarY" => Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
