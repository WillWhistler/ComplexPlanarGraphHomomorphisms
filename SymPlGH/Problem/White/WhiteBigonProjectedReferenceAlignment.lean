module

public import SymPlGH.Problem.AddressedPostorderBound
public import SymPlGH.Problem.White.WhiteBigonArchivedLayerReferences
public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions

/-!
# Preserve the saved-owner order in the projected white archive

Projector leaves and product instructions add no saved-owner
references. Both encodings enumerate the references of each
original operand in its existing order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Equality of the reference lists at every owner transfers
both linear use and the earlier-owner bound. -/
theorem projectedArchive_references_of_raw {raw : List (List ArchivedHostLocalInstruction)}
    {projected : List (List ProjectedHostLocalInstruction)}
    (same : projected.map AddressedPostorder.rowReferences = raw.map archivedHostRowReferences)
    (earlier : ArchivedHostEarlierReferences raw) (linear : (archivedHostReferences raw).Nodup) :
    AddressedPostorder.EarlierReferences projected ∧ (AddressedPostorder.references projected).Nodup := by
  have flat : AddressedPostorder.references projected = archivedHostReferences raw := by
    simpa only [AddressedPostorder.references,archivedHostReferences,List.flatMap] using congrArg List.flatten same
  refine ⟨?_,flat.symm ▸ linear⟩
  intro i row seen owner referenced
  have original := congrArg (fun names : List (List ℕ) => names[i]?) same
  rw [List.getElem?_map,List.getElem?_map,seen,Option.map_some] at original
  obtain ⟨old,atIndex,names⟩ := Option.map_eq_some_iff.mp original.symm
  exact earlier i old atIndex owner (names.symm ▸ referenced)

abbrev WhiteBigonProjectedReferenceAlignment.Slot := boundHostSlotBits
open WhiteBigonProjectedReferenceAlignment
abbrev N_whiteBigonProjectedReferenceAlignment := natBitEncoding
abbrev WhiteBigonProjectedReferenceAlignment.RawTape := listBitEncoding archivedHostLocalInstructionBits
abbrev ProjectedTape := listBitEncoding projectedHostLocalInstructionBits

variable {Context RawContext Strip : Type} (ctx : BitEncoding Context) (rawCtx : BitEncoding RawContext)
  (stripBits : BitEncoding Strip)
  (readOld : Program (Context × BoundHostSlot) (List ProjectedHostLocalInstruction) (prodBitEncoding ctx Slot)
      ProjectedTape)
  (readRaw : Program (RawContext × BoundHostSlot) (List ArchivedHostLocalInstruction) (prodBitEncoding rawCtx Slot)
      RawTape)
  (address : Program Strip ℕ stripBits N_whiteBigonProjectedReferenceAlignment)

end SymPlGH.Record
