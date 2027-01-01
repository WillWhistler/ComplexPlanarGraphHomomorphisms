module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardDegreeTwoControls

/-!
# The three literal primal pieces of the degree-two edit

All four old half-edges are retained in one next primal tree.
The same tree contains the old centre and both opposite root
placements, with their original occurrences and vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation SymPlGH.Algorithm.Pfaffian
open Equiv Equiv.Perm SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph Set

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
private abbrev livePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

end SymPlGH.Record
