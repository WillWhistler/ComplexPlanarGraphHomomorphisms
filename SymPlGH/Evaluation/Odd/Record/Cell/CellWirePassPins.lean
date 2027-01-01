module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Codes.CarrierPassPins
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul

/-!
# The passage of a letter of the datum with the wire on the copies of its carrier (Lemmas 15.17 and 13.19)

Lemma 15.17 (the lifted cut: on an opened copy the matrix on the centre points is a
permutation; the product and unit squares carry the block at `i` to the block at that permuted index, and the
transported index is used at the far end of a passage), Lemma 13.19 (crossings extend to words by cabling),
Section 15.

The passage of the datum with the wire through a word is the passage of the regular frame through the carrier of the
word (`ResolvedChargedData.adjoinWire_wordPassC_c`). When the passages of the codes through that carrier are in pin
form on copies `P_w` with matrices `T_w`, the passage of the word is in copy form with the compressed matrices
`ιᴴ T_w ι` of the frame word (`ResolvedChargedData.adjoinWire_wordPassC_copyForm`).

A matrix `T̃` of the frame word that is multiplicative for the full product and commutes with the regular projection
compresses to a multiplicative matrix of the reference (`FrameResolution.compress_mul_compMul`), and a multiplicative
matrix `T` of the reference moves left multiplications, `T L_x = L_y T` for `y = T x`
(`RecordDatum.mul_leftMulC_of_mul`). So on the range of a matrix lying in one copy `w₀`, the left multiplication by
`z` passes the letter to the left multiplication by the transported point `z'` with `ιᴴ T_(w₀) ι z' = z`
(`ResolvedChargedData.adjoinWire_move_of_pins`): the move of the selector readings at the transported point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end RecordDatum

section FrobFrame

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record PhysicalFrame

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool)

/-- **The product of the datum with the wire read in `ℂ` is the compressed product of the frame word.** -/
theorem adjoinWire_emb_mul (i a b : Fin k) :
    X.L.complexEmbedding ((X.adjoinWireDatum E s).mul i (a, b)) = Cd.compMul R.ι i (a, b) :=
  X.emb_mul_eq i a b

end ResolvedChargedData

end FrobFrame

end SymPlGH.Evaluation.Odd.Record
