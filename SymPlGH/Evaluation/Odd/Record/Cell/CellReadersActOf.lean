module

public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersParts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersNatural
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of the comparison codes of a cell at every frame from the parts of their action (Lemma 15.17)

Lemmas 15.16 and 15.17 (the action of the
opened `J` on the pair through the passed partition of the actions of its points, its positions at the centre, its
right linearity), Lemma 15.17 (the rank `d_B` on both sides), Lemma 13.19.

The parts of the action of the comparison codes of a cell (`RNatCell.CellReadersParts`): the actions of the points of
the opened words of the codes with algebraic entries, an actual coaction of the adjoint slices and a natural dagger
action by slices; the traces `d_B conj(η_h)` of the slices (the counit form, `d_B` the block dimension of the cell); the
naturality of the slices for the passages of every code through the carrier of the pair; the places of the points of
`J` of right trace `d_B tr E_β` against the inverse passage of every block unit `E_β` of the reference through the
pair word of every resolved charged datum; positions of the places at as many points as the places of the centre,
with copies of the points on the two letters of the pair. The block dimension is positive
(`RNatCell.hostDB_pos`) and the naturality gives the carried form and the right linearity of the readers at every
resolution (`OpenedCompReaders.pairCarried_of_natural`, `OpenedCompReaders.pairRight_of_natural`), so the parts give the
readers of the comparison codes of the cell (`RNatCell.cellReadersAct_of`). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker
open SymPlGH.Even.Record (PassReaderNatural)
open ComplexRecordData (carriedFibre)

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp

/-- **The parts of the action of the comparison codes of a cell** (Lemmas 15.16 and 15.17): the actions `Act` of the
points of the opened words of the codes, with algebraic entries, an actual coaction of the adjoint slices and a natural
dagger action by slices; the slices have the traces `d_B conj(η_h)` of the counit, `d_B` the block dimension of the
cell; the slices are natural for the passages of every code through the carrier of the pair; at every resolved charged
datum the places of the points of `J` have right trace `d_B tr E_β` against the inverse passage of every block unit
`E_β` through the pair word; the places act by the legs of an actual chart; the places have positions at `kZ` points,
`kZ` the number of places of the centre at every system of coordinates, and the copies of the points on either letter of
the pair cut the projection of a place to itself at its position and to zero elsewhere. -/
structure RNatCell.CellReadersParts (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    where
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
  /-- The number of points of the positions. -/
  kZ : ℕ
  hk : ∀ Cd : (openedNewCodes Dt L).family.Coords, kZ = Fintype.card (Cd.X (Sum.inr RNatSort.centre))
  /-- The positions of the places at the first letter of the pair. -/
  posL : ∀ (Cd : (openedNewCodes Dt L).family.Coords) j, Cd.X (Sum.inr (RNatSort.comp j)) → Fin kZ
  /-- The positions of the places at the second letter of the pair. -/
  posR : ∀ (Cd : (openedNewCodes Dt L).family.Coords) j, Cd.X (Sum.inr (RNatSort.comp j)) → Fin kZ
  /-- The copies of the points on the first letter. -/
  copyL : Fin kZ → Matrix (Fin q) (Fin q) ℂ
  /-- The copies of the points on the second letter. -/
  copyR : Fin kZ → Matrix (Fin q) (Fin q) ℂ
  hdiagL : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k) j x c,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (copyL c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x =
        if c = posL Cd j x then R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x else 0
  hdiagR : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k) j x c,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (copyR c ⊗ₖ (1 : Matrix Unit Unit ℂ)))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x =
        if c = posR Cd j x then R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x else 0

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

end SymPlGH.Evaluation.Odd.Record
