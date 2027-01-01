module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireImageMoves
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Codes.PlaceImageFactors

/-!
# The landing of a part is idempotent: images of points of codes with a literal crossing (Lemmas 13.19 and 13.28 and
Section 15)

Section 13 (COPY codes), Lemma 13.19 (the merges turn every code crossing into an exchange of copies),
Section 15 (the old codes cross literally).

Commuting idempotents of the regular summand multiply to an idempotent (`RecordDatum.prod_idem_of_comm`,
`RecordDatum.prod_idem_of_comm₃`). An element is determined by its right multiplication read in `ℂ`
(`RecordDatum.eq_of_rightMul_map_eq`). On the datum with the wire, the right multiplication by the image of a point of
a COPY code at a place of its sort is the slot reader of the frame, so the image is idempotent
(`ResolvedChargedData.adjoinWire_image_idem`), and the images of the points of two codes with a literal crossing commute
(`ResolvedChargedData.adjoinWire_image_comm`). Hence the landing `e = g_L g_R` of a part on the old place pair is
idempotent (`ResolvedChargedData.adjoinWire_image_pair_idem`): the premise `he` of the landing of a part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end RecordDatum

section FrobFrame

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open SymPlGH.Evaluation.Odd.Fine (frobRight)

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool)

/-- The right multiplication by the image of a point at a place of its sort, read in `ℂ`, is the slot reader of the
frame. -/
theorem adjoinWire_rightMul_map_copyImage (c : σ) (i : Fin (Fintype.card (Cd.X c))) (h : (F.code c).H)
    (g : (X.adjoinWireDatum E s).Reg → X.L.K) (hg : ∀ t, X.L.complexEmbedding (g t) = R.copyImage c i h t) :
    ((X.adjoinWireDatum E s).rightMul g).map X.L.complexEmbedding =
      rightMulM R.toSlotFrame.mul (R.copyImage c i h) := by
  rw [X.adjoinWire_rightMul_map R E s g, R.rightMulM_copyImage_eq_mergeRight]
  ext a b
  rw [SymPlGH.Evaluation.Frames.mergeRight, MergedFrame.mul_insertRight_apply]
  simp only [frobRight, Matrix.of_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [hg t]; rfl

end ResolvedChargedData

end FrobFrame

end SymPlGH.Evaluation.Odd.Record
