module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedUnitVal
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The readings of the selected pieces at the host of the cell (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`; the pieces are
carried to the pair words by the identifications of the fused letters), Lemma 15.17.

At the host of the cell the letters of the bent datum are read on their wire words by `wireφ`, so the map of every
selected piece to its fused pair word is read at the unit as `1 ⊗ U` (`CellBentData.exists_unitValC_pieceφ`).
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

open scoped Notation.Eb Notation.Ib Notation.Rb_2 Notation.lawsb_2 Notation.wW_dW_etc Notation.hflW

variable {Y Np R' X E}

include Np in
/-- **The map of a selected piece of the host of the cell to its fused pair word is read at the unit as `1 ⊗ U`**
(Lemma 15.17): the letter of the piece is read on its wire word by `wireφ`, the identity on the reference
factor (`exists_unitValC_wireφ`), and the recast to the fused pair word keeps the form. -/
theorem CellBentData.exists_unitValC_pieceφ (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    ∃ U : Matrix (WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
        RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]) (WordIdx (Rb).letterDim [baseW a]) ℂ,
      (Rb).unitValC (lawsb) (I.fl.pieceφ dW hflW a) = (1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ U := by
  obtain ⟨M, hM⟩ := X.exists_unitValC_wireφ R' (Eb) (X.adjoinWireDatum_laws (Eb) false) I.hper I.h₁ I.h₂ I.hUL
    (baseW a)
  exact RecordDatum.exists_unitValC_ocast_one_kron (lawsb) _ _ hM

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
