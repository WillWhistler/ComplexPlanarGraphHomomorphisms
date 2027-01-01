module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceReadings
public import SymPlGH.Evaluation.Odd.Record.ImgInFieldDef
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotReaderUnitVal
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The readers of the slot pieces at the host of the cell (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`).

The reader of a fused letter at a reader is the action reader of the products of the images of the coordinates of
the codes of its legs at the slots of the legs (`map_rL_action`). When these images lie in the field of the record
(`RNatCell.ImgInField`), the reader of every slot piece of the host of the cell at a letter with readers is read at
the unit as `∑ₓ R(h_x) ⊗ ρ_x` with `h_x` in the field
(`CellBentData.exists_unitValC_rdW_slot`).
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

namespace ResolvedChargedData.ExtendedReaders

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} (E : X.ExtendedReaders)

/-- **The tuples of coordinates of the reader of a letter of the fused datum are finite**: the letters of the fused
datum are the two fused letters. -/
instance legΛ_fusedLetter_fintype (b : Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letters) :
    Fintype (E.legΛ b) :=
  @finProdT.instFintype _ _ (fun t => E.fintypeΛ b t)

/-- The tuples of coordinates of the reader of a letter of the fused datum have decidable equality. -/
instance legΛ_fusedLetter_decEq (b : Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letters) :
    DecidableEq (E.legΛ b) :=
  @finProdT.instDecidableEq _ _ (fun t => E.decEqΛ b t)

end ResolvedChargedData.ExtendedReaders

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

open scoped Notation.Eb Notation.Ib Notation.Rb_2 Notation.lawsb_2 Notation.wW_dW_etc Notation.Wb Notation.hWb
  Notation.rdW Notation.hflW

variable {Y Np R' X E}

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
