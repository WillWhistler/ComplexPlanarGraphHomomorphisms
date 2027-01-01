module

public import SymPlGH.Problem.CompiledWordOwnerRead
public import SymPlGH.Problem.OwnerWordAppendCharge
public import SymPlGH.Problem.Original.OriginalDecoderOwnerRows

/-!
# Charge the actual new signed word columns
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

private abbrev N := natBitEncoding
private abbrev B := originalDecoderOccurrencesBits

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram route
local notation "Strip" => addressedWordStripRosterProgram kindBits B kinds ports (Letter) (Route)
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits B kinds ports (Letter) (Route)

/-- A printed port seat comes from one of the original or appended
occurrence rows. The fixed local stencil supplies only its offset. -/
theorem originalDecoderOwnerLetterProgram_seat_mem (binding : OriginalDecoderOccurrences)
    (address packet : ℕ) (sign : Bool) (c : Fin cols) (j : Fin a) {seat : CornerAddress}
    (found : ((Letter).run (binding,address,packet,sign) c).2 j = some seat) :
    ∃ occurrence ∈ binding.flatten, (occurrence : LabelOccurrence).1 = seat := by
  simp only [originalDecoderOwnerLetterProgram,tableFixedPrograms_run,Program.fanout_run,
    Program.comp_run,projectFirst_run,projectSecond_run,selectFramedListGetD_run,
    finitePiGet_run,selectOptionalFramedList_run,optionGetD_run,optionIsSome_run,selectByBool_run,
    mapOptionProgram_run,constant_run] at found
  split at found
  · obtain ⟨occurrence,atPort,exactSeat⟩ := Option.map_eq_some_iff.mp found
    refine ⟨occurrence,?_,exactSeat⟩
    have within := List.mem_of_getElem? atPort
    cases lookup : binding[address]? with
    | none => simp only [lookup,Option.getD_none,List.not_mem_nil] at within
    | some ports =>
      exact List.mem_flatten.mpr ⟨ports, List.mem_of_getElem? lookup,
          by simpa only [lookup, Option.getD_some] using within⟩
  · contradiction

end SymPlGH.Record
