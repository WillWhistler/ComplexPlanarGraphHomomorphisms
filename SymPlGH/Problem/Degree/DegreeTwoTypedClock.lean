module

public import SymPlGH.Problem.Degree.DegreeTwoPaidWrappedClock
public import SymPlGH.Problem.Degree.DegreeTwoPaidRootNext
public import SymPlGH.Problem.Degree.DegreeTwoSavedMiddleRead
public import SymPlGH.Problem.Degree.DegreeTwoOpenedStackPlacement
public import SymPlGH.Problem.Degree.DegreeTwoProjectedSavedRoot
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry
public import SymPlGH.Problem.Terminal.TerminalProjectedFringeCensus
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedFactorCut
public import SymPlGH.Problem.Projected.ProjectedHostFactorTapes
public import SymPlGH.Problem.Terminal.TerminalProjectedStripReads
public import SymPlGH.Problem.Degree.DegreeTwoFoldPathBounds
public import SymPlGH.Problem.BlackBigon.BlackBigonStackVisitCoordinates
public import SymPlGH.Problem.Fielded.FieldedCheckerboardCutAgreement
public import SymPlGH.Problem.Degree.DegreeTwoSavedCornerPaths
public import SymPlGH.Problem.CopyFanPathsBound
public import SymPlGH.Problem.Terminal.TerminalProjectedLeafReads
public import SymPlGH.Problem.OpenFoldedInteriorArchive
/-!
# The numbered M2 move returns its typed word and placed successor

The same numbered result supplies the new host rows, fused root,
saved middle and live paths. A diagonal choice witnesses the typed
endpoint opening. The final read uses any flow on the saved word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n births cuts : ℕ} {P : Presentation l r} (R : ResiduePalette P) {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S} {old : WordDag ℕ n}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x
private abbrev stepAt (x : Input R) (clock : ℕ) (active : clock < (trace R x).length) :=
  (trace R x).get ⟨clock,active⟩

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram degreeTwoPaidRootReplayProgram
  degreeTwoPaidWrappedReplayProgram degreeTwoSavedWordReplayProgram degreeTwoSavedCornerReplayProgram
  degreeTwoOpenedFanFoldProgram NativeSourceOneSegment.tape

end SymPlGH.Record
