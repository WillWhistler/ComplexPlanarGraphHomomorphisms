module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredClockStackRead
public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredFanFromStack
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanNextClock
public import SymPlGH.Problem.Numbered.NumberedRootRosterDistinct

/-!
# Continue the paid black bigon at the next numbered cut

The resolver, measured fold and new host bank all use the same
retired row. The surviving COPY contours read the two original
paid handles through the emitted path banks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n births cuts : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {Q : Presentation l r} {native : ResiduePalette Q}
  {embed : Q.field.K →+* ℂ} {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource native false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow native}

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

/-- Each compressed live row evaluates against the retained archive at its original token order. -/
def ProjectedLiveRowsRead (rows : List (List ProjectedHostLocalInstruction))
    (prior trees : ℕ → ProjectedHostTree) : Prop :=
  ∀ (i : ℕ) (row : List ProjectedHostLocalInstruction), rows[i]? = some row →
    row.flatMap (readProjectedHostInstruction (fun owner => (prior owner).postorder)) = (trees i).postorder

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonMeasuredClockProgram blackBigonMeasuredClockStackProgram blackBigonStackReplayProgram
  blackBigonStackFanRootProgram blackBigonProjectedSuccessorProgram blackBigonProjectedMarksProgram
  blackBigonOneStripFanProgram blackBigonMeasuredStackFanRootProgram

end SymPlGH.Record
