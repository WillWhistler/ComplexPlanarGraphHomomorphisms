module

public import SymPlGH.Evaluation.Odd.Record.PinSlotHostMoves
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver

/-!
# The slot permutations of the bend datum with a wire read in `ℂ` (Lemmas 13.27 and 15.17)

See Lemmas 13.27 and 15.17.

The fused, bent and wired data keep the slot action of the record datum, which is the slot action `α` of the frame
read in the record field, through the numbering of the points of each sort
(`ResolvedChargedData.bendWire_slotAction_map`).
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

/-- **The slot action of the bend datum with a wire read in `ℂ` is the slot action of the frame** (Lemma 13.27). -/
theorem bendWire_slotAction_map (g : (X.bendWireDatum E false).Perms) :
    ((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding =
      R.α (SymPlGH.Evaluation.Frames.typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) g) := by
  ext i j
  exact X.hf _ (X.complexData.slotAction_mem g i j)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
