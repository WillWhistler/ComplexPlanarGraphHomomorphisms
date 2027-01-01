module

public import SymPlGH.Problem.CompiledWordOwnerCharge

/-!
# Keep the original decoder occurrence scope under signed word appends
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

/-- The bit encoding of decoder occurrences. -/
abbrev compiledWordOwnerDecoderSeatsBindings := originalDecoderOccurrencesBits
local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram route
local notation "Strip" => addressedWordStripRosterProgram kindBits compiledWordOwnerDecoderSeatsBindings kinds ports (Letter) (Route)
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits compiledWordOwnerDecoderSeatsBindings kinds ports (Letter) (Route)

namespace WordOwnerRegistry

/-- Every occupied column slot can be read in the unchanged original
decoder occurrence chart or in its retained extension. -/
def UsesDecoderSeats (registry : WordOwnerRegistry Kind a w cols) (binding : OriginalDecoderOccurrences) : Prop :=
  ∀ bundle ∈ registry.2, ∀ c slot (seat : CornerAddress), (bundle c).1.2 slot = some seat →
    ∃ hit ∈ binding.flatten, (hit : LabelOccurrence).1 = seat

/-- A registry using the seats of a prefix of the occurrences uses the seats of the whole list. -/
theorem UsesDecoderSeats.of_prefix {registry : WordOwnerRegistry Kind a w cols}
    {old new : OriginalDecoderOccurrences} (uses : registry.UsesDecoderSeats old) (kept : old <+: new) :
    registry.UsesDecoderSeats new := by
  intro bundle printed c slot seat placed
  obtain ⟨hit,source,same⟩ := uses bundle printed c slot seat placed
  obtain ⟨added,rfl⟩ := kept
  exact ⟨hit,by rw [List.flatten_append]; exact List.mem_append_left _ source,same⟩

end WordOwnerRegistry

private theorem stripColumnInstruction_seat_occurrence (binding : OriginalDecoderOccurrences)
    (routes : List (WordBlockRoute cols)) (address : ℕ) (row : AddressedWordRow)
    (c : Fin cols) (slot : Fin a) (seat : CornerAddress)
    (placed : (stripColumnInstruction kindBits compiledWordOwnerDecoderSeatsBindings kinds ports (Letter) binding routes address row c).1.2 slot =
      some seat) :
    ∃ occurrence ∈ binding.flatten, (occurrence : LabelOccurrence).1 = seat := by
  unfold stripColumnInstruction at placed
  dsimp only at placed
  split at placed
  · split at placed <;> split at placed <;> contradiction
  · cases symbol : row.1 with
    | none => simp only [symbol,Option.map_none,Option.getD_none,reduceCtorEq] at placed
    | some packet =>
        simp only [symbol,Option.map_some,Option.getD_some] at placed
        exact originalDecoderOwnerLetterProgram_seat_mem kindBits kinds stencil binding address packet.1 packet.2
          c slot placed

/-- Installation of the signed suffix retains original seat names.
Cat, dual and constant rows add no new assignment slots. -/
theorem appendCompiledWordOwnerTapeProgram_usesDecoderSeats (column : Fin cols)
    (prior : WordOwnerRegistry Kind a w cols) (binding : OriginalDecoderOccurrences)
    (words : AddressedWord) (uses : prior.UsesDecoderSeats binding) :
    ((Append column).run (prior,binding,words)).UsesDecoderSeats binding := by
  rw [appendCompiledWordOwnerTapeProgram_run,appendWordOwnerRowsProgram_run]
  intro bundle printed col slot seat occupied
  rcases List.mem_append.mp printed with kept | added
  · exact uses bundle kept col slot seat occupied
  · obtain ⟨raw,marked,rfl⟩ := List.mem_map.mp added
    have source : raw ∈ ((Strip).run (binding,words,(0,column))).1 := List.mem_of_mem_drop marked
    rw [addressedWordStripRosterProgram_run] at source
    obtain ⟨index,within,rfl⟩ := List.mem_mapIdx.mp source
    exact stripColumnInstruction_seat_occurrence kindBits kinds ports stencil binding _ index words[index]
      col slot seat occupied

end SymPlGH.Record
