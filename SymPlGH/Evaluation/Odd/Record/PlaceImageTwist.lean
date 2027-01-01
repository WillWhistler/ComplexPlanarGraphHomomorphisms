module

public import SymPlGH.Evaluation.Odd.Record.PinSlotTie
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints

/-!
# The slot action of the bend datum moves the images of the points to the moved places (Lemmas 13.27 and 15.17)

Lemma 13.27 (rule 2: the slot action moves the images of the points), Lemma 15.17.

The slot action of the bend datum with a wire, read in `ℂ`, is the slot action of the frame
(`ResolvedChargedData.bendWire_slotAction_map`), which moves the image of a point at a place to its image at the
moved place (`FrameResolution.α_mulVec_copyImage`); so the twist of an image by the slot action of a position is the
image at the place of the position (`ResolvedChargedData.bendWire_slotAction_copyImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders)

/-- **The slot action of the bend datum moves the image of a point at a place to its image at the moved place**
(Lemma 13.27). -/
theorem bendWire_slotAction_copyImage (g : (X.bendWireDatum E false).Perms) (s : σ)
    (i : Fin (Fintype.card (Cd.X s))) (h : (F.code s).H) :
    ((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *ᵥ R.copyImage s i h =
      R.copyImage s (g s i) h := by
  rw [X.bendWire_slotAction_map E g]
  exact R.α_mulVec_copyImage g s i h

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
