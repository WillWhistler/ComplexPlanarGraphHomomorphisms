module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceOwnBlockOfParts
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyFormTwist
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The parts of a selected piece at a copy from the reading of its reader (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`; reading
the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`).

When the reader `Θ` of a slot piece is read at the unit as `∑ₓ R(h_x) ⊗ ρ_x` and the map `φ` carrying it to a pair
word as `1 ⊗ U`, the piece `φ† (z Θ) φ` cut by a central `z` is read as the sum of the parts
`R(z h_x) ⊗ (U ρ_x U†)` (`RecordDatum.wordMatChart_piece_parts`). A right multiplication `R(e)` fixes the part of `x`
as soon as `(z h_x) e = z h_x` (`RecordDatum.rightMulC_kron_mul_part`). So a copy with the copy form
`∑_h C_h (R(e_h) ⊗ 1)` whose columns select, through an action `G`, the point `s x` on the part of `x`, and whose
element at the selected point fixes `z h_x`, has the copy form and the parts of the piece fixed at the selected points
(`RNatCell.copyFixPart_of_reading`). At a position of a slot orbit, the twist of a sum of states after right
multiplications has such a copy form (`RecordDatum.unitValC_otwist_copyForm`;
`RNatCell.copyFixPart_otwist_of_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The parts of a selected piece read through an action reader** (Lemma 15.17): for `Θ` read as `∑ₓ R(h_x) ⊗ ρ_x`,
`φ` read as `1 ⊗ U` and a central `z`, the piece `φ† (z Θ) φ` is read as `∑ₓ R(z h_x) ⊗ (U ρ_x U†)`. -/
theorem wordMatChart_piece_parts {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) {χ : Type} [Fintype χ]
    (hx : χ → R.Reg → L.K) (ρ : χ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (hrd : R.unitValC laws Θ = ∑ x, (R.rightMul (hx x)).map L.complexEmbedding ⊗ₖ ρ x) :
    wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) =
      ∑ x, (R.rightMul (R.prod z (hx x))).map L.complexEmbedding ⊗ₖ (U * ρ x * Uᴴ) := by
  rw [wordMatChart_piece laws hφ hz hΘ, hrd, hU, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : R.leftMulC z * (R.rightMul (hx x)).map L.complexEmbedding =
      (R.rightMul (R.prod z (hx x))).map L.complexEmbedding := by
    rw [leftMulC, hz, ← Matrix.map_mul, rightMul_mul_rightMul laws, ← IsCentral.prod_comm _ hz]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, e, one_kron_mul_kron_conj]

end RecordDatum

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb

end RNatCell

end Pieces

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

/-! ### The host of the cell -/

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

open scoped Notation.Eb Notation.Ib_2 Notation.Wb_2 Notation.hWb_2 Notation.Rb_4 Notation.lawsb_5 Notation.wW_baseW
  Notation.dW_5 Notation.hflI Notation.hflW_2 Notation.rdW_2 Notation.AtI_2

set_option hygiene false in
local notation "gI" => I.O.shift (vsel c₀ a)

set_option hygiene false in
local notation "ZW" => [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
  RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]

set_option hygiene false in
local notation "UZ" => (1 : Matrix (WordIdx (Rb).letterDim (ZW)) (WordIdx (Rb).letterDim (ZW)) ℂ)

set_option hygiene false in
local notation "BF" h:max x:max => ((((Rb).rightMul ((Rb).slotAction (gI) *ᵥ γ (I.A.act (gI)⁻¹ k) h)).map
  X.L.complexEmbedding ⊗ₖ (UZ)) *
  (((Rb).rightMul ((Rb).prod c₀ (hx x))).map X.L.complexEmbedding ⊗ₖ (U * ρ x * Uᴴ)))

variable {Y Np R' X E}

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
