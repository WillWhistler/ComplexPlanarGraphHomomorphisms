module

public import SymPlGH.Problem.RoutedParentFrameCorrect
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import Mathlib.Data.List.Dedup

/-!
# Exact state rows of a bounded leaf

For a fixed leaf stencil, all independent label assignments
form a fixed finite set. Group its actual nonzero reads by
state and retain each fibre in full. The nullary fibre is
represented by the empty assignment word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open scoped Classical

variable {d n : ℕ} {State : Type}

abbrev LeafAssignments (d n : ℕ) := Fin n → Fin d

/-- The local leaf fibre with its actual independent occurrences,
including all original assignments realizing the displayed state. -/
def fixedLeafStateFrame (read : LeafAssignments d n → Option State) (state : State) : RecordFrameCode d :=
  (List.replicate n (), ((Finset.univ.toList : List (LeafAssignments d n)).filter
    fun labels => decide (read labels = some state)).map List.ofFn)

/-- One physical roster on the independent occurrences. Its
common marker word is present even if no state is realized. -/
abbrev LeafStateRoster (d : ℕ) (State : Type) :=
  List Unit × List (State × RecordFrameCode d)

/-- The bit encoding of `LeafStateRoster d State`. -/
abbrev leafStateRosterBits (d : ℕ) (bits : BitEncoding State) : BitEncoding (LeafStateRoster d State) :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding (prodBitEncoding bits (recordFrameCodeBits d)))

/-- The catalogue omits the absent read and takes one exact
fibre for each state that is attained. -/
def fixedLeafStateRoster (read : LeafAssignments d n → Option State) : LeafStateRoster d State :=
  (List.replicate n (), (((Finset.univ.toList : List (LeafAssignments d n)).filterMap read).dedup).map
    fun state => (state,fixedLeafStateFrame read state))

variable {Tag : Type} [Fintype Tag]
variable (tagBits : BitEncoding Tag) (stateBits : BitEncoding State)
variable (arity : Tag → ℕ) (read : (tag : Tag) → LeafAssignments d (arity tag) → Option State)

include arity read in
/-- The finite leaf menu is a fixed constant-size lookup.
Different tags retain their original numbers of occurrences. -/
def fixedLeafStateRosterProgram :
    Program Tag (LeafStateRoster d State) tagBits (leafStateRosterBits d stateBits) :=
  fixedFiniteValueTableProgram tagBits (leafStateRosterBits d stateBits) Finset.univ.toList
    (fun tag => fixedLeafStateRoster (read tag)) ([],[])

/-- Running `fixedLeafStateRosterProgram` on `tag` returns `fixedLeafStateRoster (read tag)`. -/
@[simp] theorem fixedLeafStateRosterProgram_run (tag : Tag) :
    (fixedLeafStateRosterProgram tagBits stateBits arity read).run tag =
      fixedLeafStateRoster (read tag) :=
  fixedFiniteValueTableProgram_mem tagBits (leafStateRosterBits d stateBits) Finset.univ.toList
    (fun tag => fixedLeafStateRoster (read tag)) ([],[]) tag
    (Finset.mem_toList.mpr (Finset.mem_univ tag))

end SymPlGH.Record
