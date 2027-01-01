module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSurvivingBlockPartition
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceOrbitReading
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of a live slot piece at a central element by its parts (Lemma 15.17)

Lemma 15.17 (the reading `∑_l R(c₀ h_l) ⊗ N_l` of a piece by its parts).

`RNatCell.CellBentData.piece_parts`: at a central `c₀` the reading of the live slot piece `a = smPieceAt b (some j)` is
`∑_x R(c₀ h_x) ⊗ N_x`, with `h_x` the lifted images of the reader of the piece and `N_x = U ρ_x Uᴴ` its parts through
the fused letter (`RecordDatum.wordMatChart_piece_reindex`). This is the premise `hY` of
`RNatCell.CellBentData.pieceSurvivingBlock_of_atomPartition`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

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
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker
section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "MCP" => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCT" T:max k:max => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))


include Np in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The reading of a live slot piece at a central element by its parts** (Lemma 15.17). -/
theorem CellBentData.piece_parts (I : CellBentData Y Np R' X E) (hI : ImgInField X E)
    (hpos : ∀ b, 0 < (Ib).datum.readerCount b) (c₀ : (Rb).Reg → X.L.K) (hc : (Rb).IsCentral c₀)
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)) :
    let a := (Ib).datum.smPieceAt b (some j)
    ∃ (χ : Type) (_ : Fintype χ) (h : χ → (Rb).Reg → X.L.K) (Nl : χ → Matrix (YPa a) (YPa a) ℂ),
      MCP = ∑ l, ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding ⊗ₖ Nl l := by
  intro a
  have hrd := (I.exists_pieceRho hI hpos a).choose_spec _ ((Ib).datum.slotMateEquiv_symm_pieceAt b j)
  have hPr := RecordDatum.wordMatChart_piece_reindex (lawsb) (I.fl.obimod_pieceφ (d := dW) hflW a) hc
    (RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a) (I.unitValC_pieceφ a) _ _ hrd
    (Equiv.refl _) _ _ (fun _ => rfl) fun _ => rfl
  exact kex% ((Eb).legΛ ((Ib).datum.slotPieceOf a).1) inferInstance
    (fun x => imgLift X E hI ((Ib).datum.slotPieceOf a).1
      ⟨((Ib).datum.slotPieceOf a).2.val, RecordDatum.slotPiece_lt _ (hpos _)⟩ x)
    (fun x => I.pieceU a * I.pieceRho hI hpos a x * (I.pieceU a)ᴴ) hPr

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
