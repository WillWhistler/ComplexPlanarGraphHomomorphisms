module

public import SymPlGH.Evaluation.Odd.Record.CodeImageCentral
public import SymPlGH.Evaluation.Odd.Record.PositionMapCupSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The image of a position vector at one slot as a scalar of the bend datum (Section 15)

Lemma 15.17 (the `Z` controls of the comparison code are kept by the crossings and the
passages), Lemma 15.17.

At the bend datum a lift of the image `γ_i(v)` of a vector crossing every code as a unit is central
(`ResolvedChargedData.bendWire_isCentral_codeImage`); at the host of the cell, when `v` also passes the carrier of the
pair of the left shore as a unit, it is a scalar of the whole lifts passing the embedded letters
(`RNatCell.CellBentData.mem_of_codeImage`): the place form of `CellBentData.mem_of_positionMapSum_cup`. The
places of the blocks of a moved vacuum are a bijection of the blocks onto the places
(`RecordDatum.LabelAction.bijective_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker Matrix

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rd : RecordDatum L}

end RecordDatum

section Bend

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

/-- **A lift of the image of a vector crossing every code as a unit is central in the bend datum.** -/
theorem ResolvedChargedData.bendWire_isCentral_codeImage
    (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders)
    (hP : ∀ s, (F.code s).P = 1) {s : σ} (i : Fin (Fintype.card (Cd.X s))) (v : (F.code s).H → ℂ)
    (hE : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) (F.lineCarrier s) (vecCol v))
    {g : (X.bendWireDatum E false).Reg → X.L.K} (hgC : ∀ t, X.L.complexEmbedding (g t) = codeImage R s i v t) :
    (X.bendWireDatum E false).IsCentral g := by
  refine RecordDatum.isCentral_of_complex R.toSlotFrame.mul X.emb_mul_eq ?_
  have hfun : (fun t => X.L.complexEmbedding (g t)) = codeImage R s i v := funext hgC
  rw [hfun]
  exact codeImage_central R hP i v hE

end Bend

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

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

open scoped Notation.Rb_3

include Np in
/-- **A lift of the image of a position vector is a scalar of the whole lifts passing the embedded letters**
(Section 15): for codes on their whole spaces and a vector crossing every code as a unit and passing the
carrier of the pair of the left shore as a unit. -/
theorem CellBentData.mem_of_codeImage (I : CellBentData Y Np R' X E) (hP : ∀ s, (N.family.code s).P = 1)
    {s : Bool ⊕ N.τ} (i : Fin (Fintype.card (Cd.X s))) (v : (N.family.code s).H → ℂ)
    (hE : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC N.family) (N.family.lineCarrier s) (vecCol v))
    (hV : MatrixPassNatural (unitCarrierPassage (H := _)) ((frobPairCarrier period N.V' N.W' 0).pass s)
      (vecCol v))
    {g : (Rb).Reg → X.L.K} (hgC : ∀ t, X.L.complexEmbedding (g t) = codeImage R' s i v t) :
    ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).mem g := by
  have hg := X.bendWire_isCentral_codeImage E hP i v hE hgC
  refine I.mem_of_passWirePair hg (X.bendWire_cut_wirePair E hg ?_)
  have hfun : (fun t : Fin k' => X.L.complexEmbedding (g t)) = codeImage R' s i v := funext hgC
  rw [hfun, ResolvedChargedData.pairPass_carrier X 0]
  exact carrierPass_leftMulM_codeImage R' (frobPairCarrier period N.V' N.W' 0) i v hV

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
