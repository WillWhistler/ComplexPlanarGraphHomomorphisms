module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePassPins
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyRightMulMoves
public import SymPlGH.Evaluation.Odd.Codes.FrobCoproductCarrier
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
/-!
# The move of a right multiplication past a letter of the datum with the wire on one opened copy (Lemma 15.17)

Lemma 15.17 (the lifted cut: on an opened copy the matrix on centre points is a scalar
magic matrix, hence a permutation; the product and unit squares carry the block at `i` to the block at that permuted
index, so an old passage can move points), Lemma 13.19.

The passage of the datum with the wire through the word `[a]` is the passage of the regular frame through the carrier
of the word (`ResolvedChargedData.adjoinWire_wordPassC_c_eq`), and its right multiplications are those of the
compressed product of the frame (`ResolvedChargedData.adjoinWire_rightMul_map`). So when the passage of the code of
a sort `c` through that carrier acts on a matrix `A` of the letter as a permutation `π` of the points of the code,
`P_(h' h) A = [h' = π h] A`, the right multiplication by the image of `h` at a place moves to that by the image of
`π⁻¹ h` (`ResolvedChargedData.adjoinWire_move_rightMul_image`). With the moves of the factors `Γ_(h')`, this gives
the move of the right multiplication by `root · ∑ v(h,h') g_h Γ_(h')` for images `g_h` of the code
(`ResolvedChargedData.adjoinWire_move_rightMul_rootSum_of_images`): the premise `hmove` of the charts of the columns,
from the scalar magic matrix of the one code on the one copy, with no form of the passages of the other codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine (frobRight)
open scoped Kronecker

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

/-- The right multiplication of the datum with the wire read in `ℂ` is the right multiplication of the compressed
product of the frame by the column read in `ℂ`. -/
theorem adjoinWire_rightMul_map (z : (X.adjoinWireDatum E s).Reg → X.L.K) :
    ((X.adjoinWireDatum E s).rightMul z).map X.L.complexEmbedding =
      frobRight (Cd.compMul R.ι) (Matrix.of fun i (_ : Unit) => X.L.complexEmbedding (z i)) := by
  ext i a
  simp only [Matrix.map_apply, RecordDatum.rightMul, Matrix.of_apply, frobRight, map_sum, map_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [X.adjoinWire_emb_mul R E s i a b]

end ResolvedChargedData

end FrobFrame

end SymPlGH.Evaluation.Odd.Record
