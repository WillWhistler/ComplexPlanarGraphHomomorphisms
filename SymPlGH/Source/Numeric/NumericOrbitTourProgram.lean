module

public import SymPlGH.Source.Numeric.NumericOrbitTourFold
public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Finite source-paid numeric permutation tour

One physical marker is generated per successor-table cell. The
quadratically bounded fold records that many iterates, and the
checked framed deduplicator keeps their first occurrences. The
program is total on malformed numeric rows. Its identification with
the proof-side permutation `toList` is a separate semantic theorem.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericOrbitTourProgram.N := natBitEncoding
open NumericOrbitTourProgram
abbrev NumericOrbitTourProgram.LN := listBitEncoding N
abbrev NumericOrbitTourProgram.InputEncoding := prodBitEncoding LN N
abbrev NumericOrbitTourProgram.StateEncoding := prodBitEncoding LN (prodBitEncoding N LN)

/-- Keep one copy of each value at the position of its first
occurrence in a finite numeric row. -/
def numericFirstOccurrences (values : List ℕ) : List ℕ :=
  (values.mapIdx fun index value =>
    if index = values.idxOf value then [value] else []).flatten

/-- The exact finite list of table-length iterates, before removing
repeated visits to a shorter orbit. -/
def numericOrbitTourVisits (table : List ℕ) (start : ℕ) : List ℕ :=
  (stateAfter numericOrbitTourStep (table, (start, []))
    (List.replicate table.length ())).2.2

/-- First-occurrence ordered numeric orbit tour. -/
def numericOrbitTour (table : List ℕ) (start : ℕ) : List ℕ :=
  numericFirstOccurrences (numericOrbitTourVisits table start)

/-- Standard TM2 for the complete table-length orbit tour. The
marker row is generated from table frames, never a binary count. -/
noncomputable def numericOrbitTourProgram :
    Program (List ℕ × ℕ) (List ℕ) InputEncoding LN := by
  let table : Program _ _ InputEncoding LN :=
    projectFirst LN N
  let start : Program _ _ InputEncoding N :=
    projectSecond LN N
  let empty : Program _ _ InputEncoding LN :=
    constant InputEncoding LN []
  let initial : Program _ _ InputEncoding StateEncoding :=
    table.fanout (start.fanout empty)
  let markers : Program _ _ InputEncoding
      (listBitEncoding unitBitEncoding) :=
    (mapFramedList (constant N unitBitEncoding ())).comp table
  let scanned : Program _ _ InputEncoding StateEncoding :=
    numericOrbitTourFoldProgram.comp (initial.fanout markers)
  let state : Program _ _ InputEncoding (prodBitEncoding N LN) :=
    (projectSecond LN (prodBitEncoding N LN)).comp scanned
  let visits : Program _ _ InputEncoding LN :=
    (projectSecond N LN).comp state
  exact (dedupFramedList N).comp visits

/-- The orbit tour program computes the numeric orbit tour of the table from the start. -/
@[simp] theorem numericOrbitTourProgram_run
    (table : List ℕ) (start : ℕ) :
    numericOrbitTourProgram.run (table, start) =
      numericOrbitTour table start := by
  have hconstant : (constant N unitBitEncoding ()).run =
      (fun _ : ℕ => ()) := by
    funext value
    rfl
  simp [numericOrbitTourProgram, numericOrbitTour,
    numericOrbitTourVisits, numericFirstOccurrences,
    hconstant, List.map_const']
  rfl

end SymPlGH.Source
