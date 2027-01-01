module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPortPinFilterProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Source-paid filtering of every occurrence domain

The source word carries the complete pin list. The machine enumerates the
already printed occurrence blocks, attaches their zero-based indices, and
runs the bounded single-occurrence filter on each block. Composition with
the fixed support writer gives a polynomial-time pinned-domain printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Statement SymPlGH.Diagram

abbrev N_finiteNetworkOfficialPinnedDomainsProgram := natBitEncoding
abbrev Row_finiteNetworkOfficialPinnedDomainsProgram := listBitEncoding N_finiteNetworkOfficialPinnedDomainsProgram
abbrev FiniteNetworkOfficialPinnedDomainsProgram.Block := listBitEncoding Row_finiteNetworkOfficialPinnedDomainsProgram
open FiniteNetworkOfficialPinnedDomainsProgram
abbrev FiniteNetworkOfficialPinnedDomainsProgram.Blocks := listBitEncoding Block
abbrev FiniteNetworkOfficialPinnedDomainsProgram.RawPin := ℕ × (ℕ × ℕ)
abbrev FiniteNetworkOfficialPinnedDomainsProgram.Pin := prodBitEncoding N_finiteNetworkOfficialPinnedDomainsProgram (prodBitEncoding N_finiteNetworkOfficialPinnedDomainsProgram N_finiteNetworkOfficialPinnedDomainsProgram)
abbrev FiniteNetworkOfficialPinnedDomainsProgram.Pins := listBitEncoding Pin
abbrev FiniteNetworkOfficialPinnedDomainsProgram.IndexedBlock := prodBitEncoding N_finiteNetworkOfficialPinnedDomainsProgram Block
abbrev BlockEntry := prodBitEncoding Pins IndexedBlock
abbrev BlockInput := prodBitEncoding Pins Blocks
private abbrev Markers := listBitEncoding unitBitEncoding
private abbrev SourceTail := prodBitEncoding Markers Blocks

/-- Filter one numbered occurrence block using the common physical pin
list. -/
noncomputable def rawPortPinsFilterBlockProgram :
    Program (List RawPin × (ℕ × List (List ℕ)))
      (List (List ℕ)) BlockEntry Block := by
  let N_finiteNetworkOfficialPinnedDomainsProgram := N_finiteNetworkOfficialPinnedDomainsProgram
  let B := Block
  let Ps := Pins
  let I := IndexedBlock
  let E := BlockEntry
  let pins : Program _ (List RawPin) E Ps :=
    projectFirst Ps I
  let indexed : Program _ (ℕ × List (List ℕ)) E I :=
    projectSecond Ps I
  let vertex : Program _ ℕ E N_finiteNetworkOfficialPinnedDomainsProgram :=
    (projectFirst N_finiteNetworkOfficialPinnedDomainsProgram B).comp indexed
  let rows : Program _ (List (List ℕ)) E B :=
    (projectSecond N_finiteNetworkOfficialPinnedDomainsProgram B).comp indexed
  exact rawPortPinsFilterRowsProgram.comp
    ((vertex.fanout pins).fanout rows)

/-- The block filter keeps the rows accepted by the pins. -/
@[simp] theorem rawPortPinsFilterBlockProgram_run
    (pins : List RawPin) (vertex : ℕ)
    (rows : List (List ℕ)) :
    rawPortPinsFilterBlockProgram.run (pins, (vertex, rows)) =
      rows.filter fun row =>
        decide (FiniteNetworkPortPinsAccept
          (rawPortPins pins) vertex row) := by
  rw [rawPortPinsFilterBlockProgram]
  simp only [Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    rawPortPinsFilterRowsProgram_run]
  congr 1
  funext row
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using
    (rawPortPins_accept_iff pins vertex row)

/-- Standard-TM2 writer for the entire ordered per-occurrence domain
frame, with the full source pin list paid for in the input encoding. -/
noncomputable def rawPortPinsFilterBlocksProgram :
    Program (List RawPin × List (List (List ℕ)))
      (List (List (List ℕ))) BlockInput Blocks := by
  let Ps := Pins
  let B := Block
  let Bs := Blocks
  let In := BlockInput
  let pins : Program _ (List RawPin) In Ps :=
    projectFirst Ps Bs
  let blocks : Program _ (List (List (List ℕ))) In Bs :=
    projectSecond Ps Bs
  let numbered : Program _ (List (ℕ × List (List ℕ))) In
      (listBitEncoding IndexedBlock) :=
    (enumerateFramedList B).comp blocks
  exact (retainedWordRow rawPortPinsFilterBlockProgram).comp
    (pins.fanout numbered)

/-- The blocks filter keeps the rows of each block accepted by the pins. -/
@[simp] theorem rawPortPinsFilterBlocksProgram_run
    (pins : List RawPin) (blocks : List (List (List ℕ))) :
    rawPortPinsFilterBlocksProgram.run (pins, blocks) =
      blocks.mapIdx fun vertex rows =>
        rows.filter fun row =>
          decide (FiniteNetworkPortPinsAccept
            (rawPortPins pins) vertex row) := by
  simp [rawPortPinsFilterBlocksProgram,
    enumerateFramedList_run, retainedWordRow_run,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  funext i
  simp [rawPortPinsFilterBlockProgram_run]

end SymPlGH.Bridge
