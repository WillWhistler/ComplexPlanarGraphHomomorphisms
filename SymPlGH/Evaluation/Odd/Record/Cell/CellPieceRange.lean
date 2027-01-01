module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceReadings
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The range data of the selected pieces at the host of the cell (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is carried to the pair word by the identification
of its fused letter).

Every selected piece of the host of the cell has its letter `baseW a` among the two fused letters, read on the wire
word `[wireDual, wire]`. Its reading `cellPieceφ` (the reading of the letter by the fused letters of the host, recast
to the wire word) is `1 ⊗ U` at the unit with `U = cellPieceU` explicit, and `U E_g = (A ⊗ B)` reindexed along
`[wireDual] ++ [wire]` (`cellPiece_hV`), with `g = cellPieceG`, `A = cellPieceA`, `B = cellPieceB`: `A = B = 1` on the
fused letter of the left shore, `A = U̅`, `B = U` (the source) on the fused letter of the right shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Rb_2 Notation.lawsb_2

set_option hygiene false in
local notation "dW" => (show Fin (Rb).letters from RecordDatum.wireDual (R := X.fusedDatum (Eb)))

set_option hygiene false in
local notation "baseW" =>
  (show Fin (Ib).datum.slotMatePieces → Fin (Rb).letters from RecordDatum.wemb ∘ (Ib).datum.smBase)

variable {Y Np R' X E}

include Np in
/-- **The reading of a selected piece on the wire word**: the reading of its fused letter by the fused letters of the
host of the cell, recast to `[wireDual, wire]`. -/
def CellBentData.cellPieceφ (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    (Rb).OMap [baseW a] [dW, (Rb).dual dW] :=
  X.wirePieceφ R' (Eb) (X.adjoinWireDatum_laws (Eb) false) I.UL ((Ib).datum.smBase a)

include Np in
/-- **The coordinate matrix of a selected piece on the wire word** (`wirePieceU` at its fused letter). -/
def CellBentData.cellPieceU (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    Matrix (WordIdx (Rb).letterDim ([dW] ++ [(Rb).dual dW]))
      (WordIdx (Rb).letterDim [baseW a]) ℂ :=
  X.wirePieceU R' (Eb) I.UL ((Ib).datum.smBase a)

/-- **The coordinates of the letter of a selected piece split along the wire word** (`wirePieceG`). -/
def cellPieceG (a : Fin (Ib).datum.slotMatePieces) :
    WordIdx (Rb).letterDim [baseW a] ≃
      WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [(Rb).dual dW] :=
  X.wirePieceG R' (Eb) ((Ib).datum.smBase a)

include Np in
/-- **The factor of a selected piece on the dual wire letter** (`wirePieceA`). -/
def CellBentData.cellPieceA (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ :=
  X.wirePieceA R' (Eb) I.UL ((Ib).datum.smBase a)

include Np in
/-- **The factor of a selected piece on the wire letter** (`wirePieceB`). -/
def CellBentData.cellPieceB (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ :=
  X.wirePieceB R' (Eb) I.UL ((Ib).datum.smBase a)

include Np in
/-- **The reading of a selected piece on the wire word is `1 ⊗ U` at the unit** (Lemma 15.17). -/
theorem CellBentData.unitValC_cellPieceφ (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    (Rb).unitValC (lawsb) (I.cellPieceφ a) = (1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ I.cellPieceU a :=
  X.unitValC_wirePieceφ R' (Eb) (X.adjoinWireDatum_laws (Eb) false) I.hper I.h₁ I.h₂ I.hUL ((Ib).datum.smBase a)

include Np in
/-- **The reading of a selected piece is a product on its range** (Lemma 15.17): `U E_g = (A ⊗ B)` reindexed along
`[wireDual] ++ [wire]`. -/
theorem CellBentData.cellPiece_hV (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    I.cellPieceU a * coordMatchMat (cellPieceG (X := X) (E := E) a) =
      (I.cellPieceA a ⊗ₖ I.cellPieceB a).submatrix
        (appendEquiv (Rb).letterDim [dW] [(Rb).dual dW]) id :=
  X.wirePiece_hV R' (Eb) I.UL ((Ib).datum.smBase a)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
