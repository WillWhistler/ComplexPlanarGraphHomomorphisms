module

public import SymPlGH.Problem.ArchivedHostLeafPaths
public import SymPlGH.Core.Native.NativeFringeWordPersistence
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Write the signed decoder words of an opened host product

A path rebinds the original fringe occurrence. Its strip names
read an immutable second directory, on the same old word table.
Each visit appends one dual and two concatenation instructions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_archivedHostLeafWordTape := natBitEncoding
abbrev Roots_archivedHostLeafWordTape := listBitEncoding N_archivedHostLeafWordTape
abbrev Rows_archivedHostLeafWordTape := listBitEncoding archivedHostLeafPathBits
abbrev ArchivedHostLeafWordTape.Move := prodBitEncoding N_archivedHostLeafWordTape N_archivedHostLeafWordTape
open ArchivedHostLeafWordTape
abbrev ArchivedHostLeafWordTape.Moves := listBitEncoding Move
abbrev Payload_archivedHostLeafWordTape := prodBitEncoding Roots_archivedHostLeafWordTape Rows_archivedHostLeafWordTape
/-- The bit encoding of pairs of `fringeWordTableBits` and `Payload`. -/
abbrev archivedHostLeafWordTapeBits := prodBitEncoding fringeWordTableBits Payload_archivedHostLeafWordTape

/-- The lower register is still the original occurrence index.
The upper register refers to the indicated saved strip. -/
def hostLeafStripMoves (offset : ℕ) (rows : List ArchivedHostLeafPath) : List (ℕ × ℕ) :=
  rows.flatMap fun row => row.2.map fun strip => (row.1.1,offset+strip)

def hostLeafStripRowProgram : Program (ℕ × ArchivedHostLeafPath) (List (ℕ × ℕ))
    (prodBitEncoding N_archivedHostLeafWordTape archivedHostLeafPathBits) Moves := by
  let row := projectSecond N_archivedHostLeafWordTape archivedHostLeafPathBits
  let f := (projectFirst archivedHostFringeBits Roots_archivedHostLeafWordTape).comp row
  let name := (projectFirst N_archivedHostLeafWordTape (prodBitEncoding boolBitEncoding N_archivedHostLeafWordTape)).comp f
  let offset := projectFirst N_archivedHostLeafWordTape archivedHostLeafPathBits
  let path := (projectSecond archivedHostFringeBits Roots_archivedHostLeafWordTape).comp row
  let saved := projectFirst Move N_archivedHostLeafWordTape
  let address := (projectSecond N_archivedHostLeafWordTape N_archivedHostLeafWordTape).comp saved
  let strip := add.comp (address.fanout (projectSecond Move N_archivedHostLeafWordTape))
  let visit := ((projectFirst N_archivedHostLeafWordTape N_archivedHostLeafWordTape).comp saved).fanout strip
  exact (retainedWordRow visit).comp ((name.fanout offset).fanout path)

def hostLeafStripMovesProgram : Program (ℕ × List ArchivedHostLeafPath) (List (ℕ × ℕ))
    (prodBitEncoding N_archivedHostLeafWordTape Rows_archivedHostLeafWordTape) Moves :=
  (flattenFramedList Move).comp (retainedWordRow hostLeafStripRowProgram)

private theorem hostLeafStripMovesProgram_run (offset : ℕ) (rows : List ArchivedHostLeafPath) :
    hostLeafStripMovesProgram.run (offset,rows) = hostLeafStripMoves offset rows := by
  simp only [hostLeafStripMovesProgram,Program.comp_run,retainedWordRow_run,flattenFramedList_run,
    hostLeafStripMoves,List.flatMap_def]
  rfl

/-- The replay machine uses the upper register as a
read-only strip directory. Return its original fringe prefix. -/
def archivedHostLeafWordTapeProgram :
    Program (FringeWordTable × List ℕ × List ArchivedHostLeafPath) FringeWordTable
      archivedHostLeafWordTapeBits fringeWordTableBits := by
  let state := projectFirst fringeWordTableBits Payload_archivedHostLeafWordTape
  let payload := projectSecond fringeWordTableBits Payload_archivedHostLeafWordTape
  let words := (projectFirst addressedWordBits Roots_archivedHostLeafWordTape).comp state
  let roots := (projectSecond addressedWordBits Roots_archivedHostLeafWordTape).comp state
  let strips := (projectFirst Roots_archivedHostLeafWordTape Rows_archivedHostLeafWordTape).comp payload
  let rows := (projectSecond Roots_archivedHostLeafWordTape Rows_archivedHostLeafWordTape).comp payload
  let offset := (lengthFramedList N_archivedHostLeafWordTape).comp roots
  let source := words.fanout ((appendFramedList N_archivedHostLeafWordTape).comp (roots.fanout strips))
  let tape := hostLeafStripMovesProgram.comp (offset.fanout rows)
  let replay := fringeWordReplayTapeProgram.comp (source.fanout tape)
  let replayedRoots := (projectSecond addressedWordBits Roots_archivedHostLeafWordTape).comp replay
  exact ((projectFirst addressedWordBits Roots_archivedHostLeafWordTape).comp replay).fanout
    ((takeFramedList N_archivedHostLeafWordTape).comp (offset.fanout replayedRoots))

/-- The leaf word tape program computes the archived leaf words. -/
theorem archivedHostLeafWordTapeProgram_run (words : AddressedWord) (roots stripRoots : List ℕ)
    (rows : List ArchivedHostLeafPath) :
    let next := fringeWordReplayTapeProgram.run ((words,roots ++ stripRoots),hostLeafStripMoves roots.length rows)
    archivedHostLeafWordTapeProgram.run ((words,roots),stripRoots,rows) = (next.1,next.2.take roots.length) := by
  simp only [archivedHostLeafWordTapeProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    appendFramedList_run,lengthFramedList_run,hostLeafStripMovesProgram_run,takeFramedList_run]

private theorem hostLeafStripMoves_present (roots stripRoots : List ℕ) (rows : List ArchivedHostLeafPath)
    (named : ∀ row ∈ rows, row.1.1 < roots.length ∧ ∀ strip ∈ row.2, strip < stripRoots.length) :
    ∀ move ∈ hostLeafStripMoves roots.length rows,
      move.1 < roots.length ∧ move.2 < (roots ++ stripRoots).length := by
  intro move listed
  obtain ⟨row,here,visits⟩ := List.mem_flatMap.mp listed
  obtain ⟨strip,there,rfl⟩ := List.mem_map.mp visits
  simp only [List.length_append]
  exact ⟨(named row here).1,Nat.add_lt_add_left ((named row here).2 strip there) _⟩

/-- Running the path writer retains each old word instruction
and keeps all untouched occurrence addresses. Exactly three
rows are allocated for each visit to a saved strip. -/
theorem archivedHostLeafWordTapeProgram_exact {n : ℕ} (d : WordDag ℕ n) (roots stripRoots : List ℕ)
    (fit : ∀ i ∈ roots ++ stripRoots, i < n) (rows : List ArchivedHostLeafPath)
    (named : ∀ row ∈ rows, row.1.1 < roots.length ∧ ∀ strip ∈ row.2, strip < stripRoots.length) :
    ∃ (width : ℕ) (final : WordDag ℕ width) (directory : List ℕ),
      archivedHostLeafWordTapeProgram.run ((d.addressedWord,roots),stripRoots,rows) = (final.addressedWord,directory) ∧
      width = n + 3*(hostLeafStripMoves roots.length rows).length ∧
      d.addressedWord <+: final.addressedWord ∧ directory.length = roots.length ∧
      (∀ word ∈ directory, word < width) ∧
      ∀ i, i ∉ rows.map (Prod.fst ∘ Prod.fst) → directory[i]? = roots[i]? := by
  let moves := hostLeafStripMoves roots.length rows
  have names := hostLeafStripMoves_present roots stripRoots rows named
  have present : ∀ move ∈ moves, move.1 < (roots ++ stripRoots).length ∧ move.2 < (roots ++ stripRoots).length :=
    fun move listed => ⟨(names move listed).1.trans_le (by simp), (names move listed).2⟩
  obtain ⟨width,table,dir,reached,grows,counts,within,_⟩ := d.fringeWordReplayPrefix_exact
    (roots ++ stripRoots) fit moves present
  have run := (d.fringeWordReplayTapeProgram_exact (roots ++ stripRoots) fit moves present).trans reached
  have keep := d.fringeWordReplayTape_preserves (roots ++ stripRoots) fit moves present
  dsimp only at keep
  rw [run] at keep
  refine ⟨width,table,dir.take roots.length,?_,grows,keep.1,?_,?_,?_⟩
  · rw [archivedHostLeafWordTapeProgram_run,run]
  · exact List.length_take_of_le (by rw [counts,List.length_append]; omega)
  · intro word found
    exact within word (List.mem_of_mem_take found)
  · intro i outside
    by_cases valid : i < roots.length
    · rw [List.getElem?_take_of_lt valid,keep.2.2 i,List.getElem?_append_left valid]
      intro hit
      obtain ⟨move,atMove,rfl⟩ := List.mem_map.mp hit
      obtain ⟨row,here,uses⟩ := List.mem_flatMap.mp atMove
      obtain ⟨strip,_,rfl⟩ := List.mem_map.mp uses
      exact outside (List.mem_map.mpr ⟨row,here,rfl⟩)
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by omega)]

end SymPlGH.Record
