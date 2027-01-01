module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The snake identities and the self-adjoint slot readers of the bend datum with the wire (Section 15)

Lemmas 15.17 and 15.23.

The readers of the slot pieces carried to a datum with a wire are self-adjoint, with the snake identities and the
standard bends (`RecordDatum.wireSmReader_oadj`). At the fused charged datum with the rotations of its coupons and the
wire of the shore `false`, the bend datum has the snake identities (`ResolvedChargedData.bendWire_snake`) and its
slot readers are self-adjoint (`ResolvedChargedData.bendWire_smReader_oadj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The readers of the slot pieces carried to the datum with a wire are self-adjoint** (Section 15),
with the snake identities and the standard bends. -/
theorem wireSmReader_oadj {W : R.WireLetters} (laws : R.Laws) (hW : W.Laws) (snake : R.Snake)
    (hsb : R.StandardBends) (a : Fin R.slotMatePieces) :
    oadj (adjoinWire_laws laws hW) (wireSmReader W laws a) = wireSmReader W laws a :=
  (adjoinWire_map_oadj (W := W) laws hW (R.smReader laws a)).symm.trans
    (congrArg (adjoinWireMap W [R.smBase a] [R.smBase a]) (R.smReader_adj laws snake hsb a))

end RecordDatum

open SymPlGH.Evaluation.Frames

namespace ResolvedChargedData

variable {qP : ℕ} {P : SymPlGH.TwoSorted.Presentation qP qP} {Rp : SymPlGH.TwoSorted.ResiduePalette P}
  {D : SymPlGH.TwoSorted.FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ]
  [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

open scoped Notation.Ib Notation.Wb Notation.hWb

/-- **The readers of the slot pieces of the bend datum with the wire are self-adjoint** (Section 15). -/
theorem bendWire_smReader_oadj (a : Fin (Ib).datum.slotMatePieces) :
    RecordDatum.oadj (RecordDatum.adjoinWire_laws (Ib).laws (hWb)) (RecordDatum.wireSmReader (Wb) (Ib).laws a) =
      RecordDatum.wireSmReader (Wb) (Ib).laws a :=
  RecordDatum.wireSmReader_oadj (Ib).laws (hWb) (X.fusedBend_snakeSys E.srt E.rs E.readerL)
    (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) a

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
