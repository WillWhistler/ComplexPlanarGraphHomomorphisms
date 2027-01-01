module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePositions
public import SymPlGH.Evaluation.Odd.Record.Cell.CellImgInField
public import SymPlGH.Evaluation.Odd.Record.CompPlaceUnitNonzero
public import SymPlGH.Evaluation.Odd.Record.BendWireSnake
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.CodeImageStar
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The place laws at the host of the cell from position vectors (Lemma 15.17)

Lemma 15.17 (the positions of `Z` at the two ends of a letter), Lemmas 13.19 and 15.17 (the slot embeddings are star
maps).

The lifts of the place laws are chosen: the images `γ_i(P_c)` of the position vectors at the slot of a piece lie in the
field of the record, so they have lifts `a_c` (`CellBentData.placeLaws_of_positionLaws`); the lifts are self-adjoint
when the position vectors are fixed by the star of the code and cross every code as a unit
(`ResolvedChargedData.bendWire_star_codeImage`, from `conjTranspose_leftMulM_codeImage`), and the block actions read on
the slot pieces as the right multiplications by the images (`CellBentData.PlacePositionLaws`, complex form). At the
cell's own codes, `RNatBentPlacePositions` gives `RNatBentPlaceLawsMates` (`rnatBentPlaceLawsMates_of_positions`).
The images at the slot of the comparison code of a fused letter lie in the field when the entries of the position
vector do.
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

section Bend

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => q)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}

/-- **A lift of the image of a self-adjoint vector crossing every code as a unit is self-adjoint in the bend datum**
(Lemma 13.19), for codes on their whole spaces. -/
theorem ResolvedChargedData.bendWire_star_codeImage
    (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders)
    (hP : ∀ s, (F.code s).P = 1) {s : σ} (i : Fin (Fintype.card (Cd.X s))) (v : (F.code s).H → ℂ)
    (hE : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) (F.lineCarrier s) (vecCol v))
    (hv : ∀ h, ∑ h', (F.code s).cup h h' * star (v h') = v h)
    {g : (X.bendWireDatum E false).Reg → X.L.K} (hgC : ∀ t, X.L.complexEmbedding (g t) = codeImage R s i v t) :
    (X.bendWireDatum E false).star g = g := by
  refine RecordDatum.star_eq_of_complex (X.bendWireDatum_laws E false) R.toSlotFrame.mul X.emb_mul_eq g ?_
  have hfun : (fun t => X.L.complexEmbedding (g t)) = codeImage R s i v := funext hgC
  rw [hfun]
  exact conjTranspose_leftMulM_codeImage R hP s i v hE hv

/-- **The complex reading of the right multiplication by a lift of an image** is the right multiplication by the
image. -/
theorem ResolvedChargedData.bendWire_map_rightMul_codeImage
    (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) {s : σ}
    (i : Fin (Fintype.card (Cd.X s))) (v : (F.code s).H → ℂ)
    {g : (X.bendWireDatum E false).Reg → X.L.K} (hgC : ∀ t, X.L.complexEmbedding (g t) = codeImage R s i v t) :
    ((X.bendWireDatum E false).rightMul g).map X.L.complexEmbedding =
      rightMulM R.toSlotFrame.mul (codeImage R s i v) := by
  rw [RecordDatum.map_rightMul R.toSlotFrame.mul X.emb_mul_eq g]
  have hfun : (fun t => X.L.complexEmbedding (g t)) = codeImage R s i v := funext hgC
  rw [hfun]
  rfl

end Bend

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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc Notation.RMc

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC

end SymPlGH.Evaluation.Odd.Record
