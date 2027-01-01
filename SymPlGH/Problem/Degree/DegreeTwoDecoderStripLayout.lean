module

public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripReplay

/-!
# Read the changed decoder paths at a subsequent COPY layout

The selected degree-two row uses one original COPY contour. At a
later root read the original decoder labels choose their newest
ordered paths, still distinct from the physical corner keys.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepAnchorProgram degreeTwoDecoratedVisitsProgram degreeTwoDecoderFanProgram

end SymPlGH.Record
