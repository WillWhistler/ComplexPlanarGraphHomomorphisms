module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftDPinCut
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinWordMem
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAdjoinedBank
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLiftShapeD
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The rule at the word of the pins at the cut caps for a member of the bend frame placement (Lemma 15.17)

Lemmas 15.17 and 17.24.

* `cable_comm_of_summand_zero`: a map commutes with a vanishing summand;
* `cellPinCopy_sortedRule_sortsLeftD_pinCut_shape`: **`cellPinCopy_sortedRule_sortsLeftD_pinCut` with `hM` proved,
  for a member `G` of the bend frame placement** (the shape membership that `hrule` supplies), at the points and
  readers of the new codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.NYD Notation.eID_embD_etc Notation.DL Notation.AlphY Notation.Eb Notation.Rn_2 Notation.RLaws_2
  Notation.Rb_2 Notation.lawsb_2 Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY Notation.Xc
  Notation.Wv Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY
  Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY Notation.FJCY
  Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB Notation.XL_AD_etc Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.GW Notation.FId Notation.SwD_pD_etc Notation.V0 Notation.DbY

/-- A map commutes with a vanishing summand. -/
theorem cable_comm_of_summand_zero {A B Xh : Type} [Fintype A] [Fintype B] [Fintype Xh] [DecidableEq Xh]
    (Old : Matrix (A × Xh) (Xh × B) ℂ) (Sa : Matrix B B ℂ) (Sb : Matrix A A ℂ) (ha : Sa = 0) (hb : Sb = 0) :
    Old * ((1 : Matrix Xh Xh ℂ) ⊗ₖ Sa) = (Sb ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old := by
  subst ha hb
  rw [Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
