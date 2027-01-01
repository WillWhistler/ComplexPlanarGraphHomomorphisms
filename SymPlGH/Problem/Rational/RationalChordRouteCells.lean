module

public import SymPlGH.Problem.Numbered.NumberedRationalChordRoute
public import SymPlGH.Problem.Numbered.NumberedCellCutAccess

/-!
# The measured cells and access arms of the computed chord graph

Numbering uses the first occurrence of the side label. Thus two
different indices cannot describe the same cell even when the
stored census contains a repeated label.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured Set

variable {n : ℕ} (H : Plane ≃ₜ Plane) (chords : Fin n → RationalSweptSegment)

abbrev RationalChordRouteCells.start := rationalRoundChordStart H chords
open RationalChordRouteCells
abbrev RationalChordRouteCells.finish := rationalRoundChordEnd H chords
private abbrev window := roundChordCells H (start H chords) (finish H chords)
private abbrev census := rationalChordCellCensusProgram.run (List.ofFn chords)
private abbrev label (x : Plane) := List.ofFn (roundChordCellLabel H (start H chords) (finish H chords) x)

variable (pOn : ∀ i : Fin n, start H chords i ∈ frontier (homeomorphicClosedDisk H))
  (qOn : ∀ i : Fin n, finish H chords i ∈ frontier (homeomorphicClosedDisk H))
  (different : ∀ i : Fin n, start H chords i ≠ finish H chords i)
  (apart : Pairwise fun i j : Fin n => Disjoint
    (range (roundDiskChord H (start H chords i) (finish H chords i)))
    (range (roundDiskChord H (start H chords j) (finish H chords j))))

end PlanarHom.MultiGraph
