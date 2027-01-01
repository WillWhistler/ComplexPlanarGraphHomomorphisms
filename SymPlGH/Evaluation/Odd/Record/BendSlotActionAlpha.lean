module

public import SymPlGH.Evaluation.Odd.Record.PinSlotTie

/-!
# The slot action of the bend datum is the slot twist of the readers (Lemmas 13.27 and 15.17)

See Lemmas 13.27 and 15.17.

The slot action of the bend datum with a wire read in `ℂ` is the slot twist `αB` of the extended readers
(`ResolvedChargedData.bendWire_slotAction_map_eq_αB`, from `bendWire_slotAction_map` and the numbering of the points of
each sort, `toSlotFrame_α`): the bridges `hα`, `hβ` of the pinned place cut of the left landing.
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

/-- **The slot action of the bend datum with a wire read in `ℂ` is the slot twist of the readers.** -/
theorem bendWire_slotAction_map_eq_αB (g : (X.bendWireDatum E false).Perms) :
    ((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding = X.αB g :=
  (X.bendWire_slotAction_map E g).trans (R.toSlotFrame_α g).symm

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
