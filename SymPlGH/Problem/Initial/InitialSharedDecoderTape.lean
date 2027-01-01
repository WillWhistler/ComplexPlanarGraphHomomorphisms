module

public import SymPlGH.Problem.Initial.InitialDecoderOwnerRecord
public import SymPlGH.Problem.Fielded.FieldedSignedReplaySeed

/-!
# Preserve the original decoder columns on a shared raw tape

Keep the individual names of every original socket and the same
decoder addresses used in the signed seed. The columns are bound
to a common chart only when reading the physical record.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2350

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeRailPiece

private abbrev RawBundle (Kind : Type) (a w cols : ℕ) := Fin cols → OwnerCornerInstruction Kind a w cols

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

local notation "Occ" => originalDecoderOccurrencesBits
local notation
    "Raw" => listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols))
local notation "In" => prodBitEncoding Occ addressedWordBits
local notation "Strip" => addressedWordStripRosterProgram kindBits Occ kinds ports
  (originalDecoderOwnerLetterProgram kindBits kinds stencil) (originalDecoderRouteProgram route)

variable {q period phasePeriod u v : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) {Q : Presentation u v}

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev Bits := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev Entries := listBitEncoding (templateOccurrenceBits Q)

variable {G : Type} [CommGroup G] {k : ℕ}

end SymPlGH.Record
