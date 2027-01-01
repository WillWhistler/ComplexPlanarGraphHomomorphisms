module

public import SymPlGH.Problem.Numbered.NumberedRootShoreProgram
public import SymPlGH.Problem.FramedNumberedRootReplay
public import SymPlGH.Problem.Degree.DegreeTwoRootDistinct

/-!
# Shore preservation on the live root roster

Every flag of a root has the same tail shore. Replacing an old
flag by a decoder records the shore at that flag. The two roots
joined across a degree-two host have the same inherited shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

/-- A root's true slots read their shores in the decoder directory.
Its other slots retain the shore of the original public dart. -/
def DecoratedRootReadsShore (tags : List Bool) (row : List DecoratedRootSlot) (side : Bool) : Prop :=
  ∀ p ∈ row, if p.1 then tags[p.2]? = some side else openedLeafShore p.2 = side

/-- Each live root has one common shore for its original flags
and its saved true decoders. -/
def RootRosterReadsShore (tags : List Bool) (rows : RootRoster) : Prop :=
  ∀ row ∈ rows, ∃ side, DecoratedRootReadsShore tags row side

private theorem RootRosterReadsShore.retain {tags : List Bool} {rows : RootRoster}
    (keep : List DecoratedRootSlot → Bool) (onShore : RootRosterReadsShore tags rows) :
    RootRosterReadsShore tags (rows.filter keep) :=
  fun row found => onShore row (List.mem_filter.mp found).1

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepRootRosterProgram fieldedCheckerboardNumberedRootMoveProgram

end SymPlGH.Record
