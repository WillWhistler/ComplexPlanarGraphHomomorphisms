module

public import SymPlGH.Problem.Live.LiveBlackHostContourOrder
public import SymPlGH.Problem.Measured.MeasuredBodyFirstLead
public import Mathlib.Data.List.Sort
public import SymPlGH.Problem.Placed.PlacedLiveBlackHostContour
public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafHostRoster
public import SymPlGH.Problem.Paid.PaidBlackFringeReplayTape

/-!
# Read the selected host's original fringe registry

The retiring dart opens the measured contact word. Each
remaining fringe selects its original numbered entry. The
same lookup supplies the shore read by the replay program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedOwnerCut
open PlanarHom.MultiGraph Set unitInterval Equiv.Perm

variable {Left Right : Type*} {count : ℕ} {source : Source.MapCode}

/-- Only the numbered contacts on the measured host require a
placement. Other positions in the printed tag table may refer
to other hosts, retired occurrences or other word nodes. -/
abbrev FringeRegistry {Fringe : Type} (number : Fringe ↪ Fin count) (Left Right : Type*) :=
  {i : Fin count // i ∈ range number} → Left ⊕ Right

/-- Access the entry with the same original number as the
measured contact. -/
def FringeRegistry.at {Fringe : Type} {number : Fringe ↪ Fin count}
    (registry : FringeRegistry number Left Right) (f : Fringe) : Left ⊕ Right :=
  registry ⟨number f,mem_range_self f⟩

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
