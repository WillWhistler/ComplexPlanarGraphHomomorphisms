module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentOneLetterPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightCopyColumn
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The pinned bent single-letter composite with its copy column (Lemma 15.17)

Lemma 15.17.

The pinned value of the bent single-letter composite together with its scaled reference column, the second leg at
the centre (`RNatCell.bentOneLetter_pinned_and_column`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Bent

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

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.HostY Notation.KW Notation.PW Notation.eH
  Notation.Rn_2 Notation.UL₀ Notation.p₀

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.EActY Notation.cw Notation.dW_3 Notation.cab1 Notation.S1L_G1 Notation.W1 Notation.AlphY
  Notation.Cc


set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000 in
/-- The pinned value of the bent single-letter composite together with its copy column, from the naturality of the
block passages and cell charts. -/
theorem bentOneLetter_pinned_and_column
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNE : CellNatural Y N R' X (Eb) (𝟙 (blockWord Y false)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends') :
    ∃ P₁ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
        (WordIdx (Rb).letterDim ((((AlphY).rword (HostY).obj).map (cw)) ++ [(Rb).dual dW])) ℂ,
      (Rb).unitValC (lawsb) (G1) = (∑ s : oneSlotPt S,
        frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) ⊗ₖ P₁ s) ∧
      ∀ b : (zWordCode Y).codeR.H,
        (X.L.complexEmbedding (cellBlockRoot Y X) * X.L.complexEmbedding (cellTurnedScale Y X)) •
          (P₁ (oneSlotRefPt S) * RecordDatum.colExt [(Rb).dual dW] (Cc (b,b) (oneSlotRefPt S))) =
        Y.secondLegAtCentre b := by
  have hw : [cw false] = cellWord Y N R' X E (W1) := rfl
  have hu : cellHostWord Y N R' X E (HostY).obj ++ [cw false] = cellWord Y N R' X E ((HostY).obj ⊗ (W1)) := rfl
  have hv : [cw false] ++ cellHostWord Y N R' X E (HostY).obj = cellWord Y N R' X E ((W1) ⊗ (HostY).obj) := rfl
  have hn : turnedClassCount pair ≠ 0 := by apply turnedClassCount_ne
  refine ⟨fun s =>
      ((Matrix.of fun z y => pairReadAll Y (cab1 ≫ cellSideLU Y) (s, z) (s, y)).submatrix
        (cellWordEquiv Y N R' X E (W1)) (cellWordEquiv Y N R' X E ((HostY).obj ⊗ (W1)))).submatrix
          (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hw))
          (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hu)), ?_, ?_⟩
  · kernel_exact unitValC_bentOneLetter_pinned Y R' X E hK hO hNB hNC hNE hcup hpiv hw hu hv
  · intro b
    kernel_exact right_copy_column Y N R' X E hcup hn hw hu b


end RNatCell
end Bent
end SymPlGH.Evaluation.Odd.Record
