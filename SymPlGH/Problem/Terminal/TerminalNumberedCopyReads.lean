module

public import SymPlGH.Problem.Numbered.NumberedRootShoreLayout
public import SymPlGH.Problem.Terminal.TerminalPhysicalHostLayouts

/-!
# Read both terminal COPY corners in the numbered state

The two original folded contacts select their own current root
rows. The same decoder directory reads both fans, in their
original orders and on their opposite public shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_terminalNumberedCopyReads := FieldedNonzeroConnectedInput D.residuePalette
abbrev TerminalNumberedCopyReads.graph (x : Input_terminalNumberedCopyReads D) := x.val.val.val.val.graph
open TerminalNumberedCopyReads
abbrev TerminalNumberedCopyReads.source (x : Input_terminalNumberedCopyReads D) := publicBlockFaceMap (graph D x)
abbrev TerminalNumberedCopyReads.trace (x : Input_terminalNumberedCopyReads D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev rootsAt (x : Input_terminalNumberedCopyReads D) (clock : ℕ) := (stateAfter fieldedCheckerboardNumberedRootMoveProgram.run
  ((framedInitialNumberedRootRosterProgram D).run x) ((trace D x).take clock)).1

abbrev TerminalNumberedCopyReads.baseSite (input : SelectedHostRecipeInput) :=
  checkerboardBlackSocketPair input.1.2 (foldedWhiteStepSlotsProgram.run input.1.1).1

abbrev TerminalNumberedCopyReads.tipSite (input : SelectedHostRecipeInput) :=
  checkerboardBlackSocketPair input.1.2 (foldedWhiteStepSlotsProgram.run input.1.1).2.1

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram foldedWhiteStepSlotsProgram

/-- Read the actual root containing the original name of a
dart, using the current placed rotation read. -/
theorem LiveRootContoursRead.select_original {n : ℕ} {rotation : Equiv.Perm (Fin n)}
    {name : Fin n → ℕ} {roots : RootRoster} (live : LiveRootContoursRead rotation name roots)
    (d : Fin n) :
    let mark : DecoratedRootSlot := (false,name d)
    let selected := (rootWordContainingPortProgram physicalRootPortBits).run (mark,roots)
    selected ∈ roots ∧ mark ∈ selected := by
  intro mark selected
  obtain ⟨before,after,unique,_,_⟩ := live d
  obtain ⟨member,atMark,only⟩ := root_contour_selected unique
  have read : selected = before ++ mark :: after :=
    rootWordContainingPortProgram_at physicalRootPortBits mark member atMark only
  rw [read]
  exact ⟨member,atMark⟩

/-- Both final COPY reads come from the actual selected roots
and the same paid handles. -/
theorem framedCheckerboardTerminalCopyReads_live (x : Input_terminalNumberedCopyReads D)
    (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (negative : ℕ) (roots : RootRoster) (state : BoundHostState)
    (live : LiveRootContoursRead (C.current.rotationPermutation C.plane.1) (Fin.val ∘ C.origin) roots)
    (aligned : state.1.1.1.length = state.1.1.2.length)
    (onShore : RootRosterReadsShore state.1.1.2 roots) :
    let step := (trace D x).get ⟨clock,active⟩
    let input : SelectedHostRecipeInput := ((step,negative),roots,state)
    let components := terminalWhiteRawComponents input
    let side := shoreSide (publicBlockFaceHost (graph D x) (C.origin C.root))
    (∀ id ∈ copiedRootDecoderNames components.1.1 (baseSite input),
      ∃ word, state.1.1.read id = some (side,word)) ∧
    (∀ id ∈ copiedRootDecoderNames components.1.2 (tipSite input),
      ∃ word, state.1.1.read id = some (!side,word)) := by
  intro step input components side
  obtain ⟨tip,distinct,printed,opposite,_⟩ :=
    fieldedEvenCheckerboardTraceProgram_terminalHostSlots_withShore D.residuePalette x.val.val x.val.property.1
      clock active C last
  change foldedWhiteStepSlotsProgram.run step =
    ((C.origin C.root).val,(C.origin tip).val,(C.origin C.root).val,true) at printed
  have baseName : (baseSite input).1 = (C.origin C.root).val := by
    change (foldedWhiteStepSlotsProgram.run step).1 = _
    rw [printed]
  have tipName : (tipSite input).1 = (C.origin tip).val := by
    change (foldedWhiteStepSlotsProgram.run step).2.1 = _
    rw [printed]
  have copy (d : Fin C.current.dartCount) (site : CheckerboardSocketPair) (contact : site.1 = (C.origin d).val) :
      let selected := (rootWordContainingPortProgram physicalRootPortBits).run ((false,site.1),roots)
      ∀ id ∈ copiedRootDecoderNames selected site,
        ∃ word, state.1.1.read id = some (shoreSide (publicBlockFaceHost (graph D x) (C.origin d)),word) := by
    intro selected
    obtain ⟨member,mark⟩ := live.select_original d
    change (rootWordContainingPortProgram physicalRootPortBits).run ((false,(C.origin d).val),roots) ∈ roots at member
    change (false,(C.origin d).val) ∈
      (rootWordContainingPortProgram physicalRootPortBits).run ((false,(C.origin d).val),roots) at mark
    rw [← contact] at member mark
    rw [← openedLeafShore_at_publicDart,← contact]
    exact fun id visited => onShore.copyWord aligned member site mark visited
  have base := copy C.root (baseSite input) baseName
  have tipRead := copy tip (tipSite input) tipName
  have written := terminalWhiteBoundHostComponentsProgram_run step negative roots state
  change components = _ at written
  rw [written]
  change shoreSide (publicBlockFaceHost (graph D x) (C.origin tip)) = !side at opposite
  rw [← opposite]
  exact ⟨base,tipRead⟩

end SymPlGH.Record
