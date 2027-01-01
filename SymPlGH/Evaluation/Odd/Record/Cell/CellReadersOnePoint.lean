module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActOf
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of the comparison codes of a cell with the positions of all places at one centre place (Lemma 15.17)

Lemma 15.17, Lemmas 13.19 and 15.17 (the places of a sort are as many as the squared
norm of the unit of its code).

The places of the centre are as many at every system of coordinates of the new codes (`centrePlaceCount`,
`centrePlaceCount_eq`), and there is one when the unit of the centre code is nonzero (`centrePlaceCount_pos`). With the
positions of all places at that place and its copy the identity, the others zero, the parts of the action of the
comparison codes without positions (`RNatCell.CellReadersActionParts`) give the parts of the readers
(`RNatCell.CellReadersActionParts.toParts`) and the readers of the comparison codes of the cell
(`RNatCell.cellReadersAct_of_action`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker
open ComplexRecordData (carriedFibre)
open SymPlGH.Even.Record (PassReaderNatural)

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp

section Count

variable (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

variable {Dt L}

end Count

/-- **The parts of the action of the comparison codes of a cell, without positions** (Lemmas 15.16 and 15.17): the
fields of `RNatCell.CellReadersParts` before the positions. -/
structure RNatCell.CellReadersActionParts (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S)
    (L : CrossLaws Dt) where
  /-- The actions of the points of the comparison codes. -/
  Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ
  actAlg : ∀ j w u v, IsAlgebraic ℚ (Act j w u v)
  hactualAdj : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) y => (placeSlice (openedPointAction Dt L Act j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
        (pairPinChart D period j))
  hρ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction Dt L Act j)
  htr : ∀ j h, (placeSlice (openedPointAction Dt L Act j) h).trace =
    cell.hostDB * star (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ())
  hnat : ∀ j t, PassReaderNatural
    ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
    ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j))) (placeSlice (openedPointAction Dt L Act j))
  hcopies : ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R')
        ((openedNewCodes Dt L).readers R')))
    (a : Fin 2), ∀ x β,
      ∑ h, (((R'.z (Sum.inr (RNatSort.comp a)) h x)ᴴ ⊗ₖ placeSlice (openedPointAction Dt L Act a) h) *
        (show Matrix (Fin k' × Fin q × Fin q × Unit) (Fin k' × Fin q × Fin q × Unit) ℂ from
          (X.pairPassB a)ᴴ * ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
            (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
          ⊗ₖ X.blockE β) * X.pairPassB a)).trace = (cell.hostDB : ℂ) * (X.blockE β).trace
  /-- The action of the points is the action by the legs of an actual chart. -/
  hlegs : cell.ActsByLegs L (openedPointAction Dt L Act)

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

end SymPlGH.Evaluation.Odd.Record
