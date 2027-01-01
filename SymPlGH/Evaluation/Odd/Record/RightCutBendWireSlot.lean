module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterImageMoves
public import SymPlGH.Evaluation.Odd.Record.PlaceCutPinnedSlot
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.PassCupAdjoint
public import SymPlGH.Util.KernelRefl

/-!
# The carry of a right multiplication by a centre image through the wire letter at the moved slot (Lemma 15.17)

See Lemma 15.17.

The carry through `[d]` of the right multiplication by the image of a point at a slot is the sum of the right
multiplications by the images of the points beside the adjoint passage blocks of the one-letter carrier
(`rightCutMat_letter_slot`, `ResolvedChargedData.rightCutMat_bendWire_slot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Matrix
namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
/-- The right cut matrix of a letter at a slot is the Kronecker product with the adjoint passage
block. -/
theorem rightCutMat_letter_slot {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {Cd : F.Coords} (Rr : Cd.FrameResolution R.rdim) (a : Fin R.letters) (V : F.Carrier (Fin (R.letterDim a)))
    (hpass : ∀ y'' r r' y, L.complexEmbedding (R.passage a (y'', r) (r', y)) = Rr.carrierPass V (y'', r) (r', y))
    (s : σ) (i : Fin (Fintype.card (Cd.X s))) (z : (F.code s).H) :
    rightCutMat (R.wordPassC laws [a]) (rightMulM Rr.toSlotFrame.mul (Rr.copyImage s i z)) =
      ∑ h, rightMulM Rr.toSlotFrame.mul (Rr.copyImage s i h) ⊗ₖ
        (passageBlock ((V.ofEquiv (Equiv.prodPUnit _)).pass s) z h)ᴴ := by
  let V' : F.Carrier (WordIdx R.letterDim [a]) := V.ofEquiv (Equiv.prodPUnit _)
  let Q : RefPassage R.Reg (WordIdx R.letterDim [a]) ℂ :=
    { c := Rr.carrierPass V'
      cinv := (Rr.carrierPass V')ᴴ
      c_cinv := (Rr.carrierPass_unitary V').2
      cinv_c := (Rr.carrierPass_unitary V').1 }
  have hc : (R.wordPassC laws [a]).c = Q.c := by
    change ((wordPassage (R.refPassage laws) [a]).c).map L.complexEmbedding = Rr.carrierPass V'
    rw [Rr.carrierPass_ofEquiv (Equiv.prodPUnit _) V, wordPassage_c]
    ext ⟨⟨y'', ⟨⟩⟩, r⟩ ⟨r', ⟨y, ⟨⟩⟩⟩
    simp only [Matrix.map_apply, wordC, Matrix.of_apply]
    simp [refPassage, hpass, reindexCarrierPassage]
  rw [rightCutMat_congr_c hc]
  exact FrobCodeFamily.Coords.FrameResolution.rightCutMat_carrierPass_image Rr V' s
    ⟨s, (Fintype.equivFin (Cd.X s)).symm i⟩ Q rfl rfl z

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool)

set_option maxHeartbeats 1000000 in
/-- The right cut matrix of a letter of the bend wire datum at a slot is the Kronecker product with
the adjoint passage block of its carrier. -/
theorem rightCutMat_bendWire_slot (a : Fin (X.bendWireDatum E s).letters) (c : σ)
    (i : Fin (Fintype.card (Cd.X c))) (z : (F.code c).H) :
    RecordDatum.rightCutMat ((X.bendWireDatum E s).wordPassC (X.bendWireDatum_laws E s) [a])
      (rightMulM R.toSlotFrame.mul (R.copyImage c i z)) =
      ∑ h, rightMulM R.toSlotFrame.mul (R.copyImage c i h) ⊗ₖ
        (passageBlock (((X.adjoinWireLetterCarrier R E s a).ofEquiv (Equiv.prodPUnit _)).pass c) z h)ᴴ := by
  kernel_exact RecordDatum.rightCutMat_letter_slot (R := X.bendWireDatum E s) (X.bendWireDatum_laws E s)
    R a (X.adjoinWireLetterCarrier R E s a)
    (fun y'' r r' y => X.adjoinWire_letterPassage_tie R E s a y'' r r' y) c i z

end ResolvedChargedData
end SymPlGH.Evaluation.Odd.Record
