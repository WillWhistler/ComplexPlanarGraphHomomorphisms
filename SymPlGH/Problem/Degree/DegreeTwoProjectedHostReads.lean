module

public import SymPlGH.Problem.Projected.ProjectedHostInverseFace
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoHostControls

/-!
# Open the numbered degree-two controls in the live projected host

The complete live row is read together with its stored archive.
In the white construction Q is a literal outside leaf of this
row, while P can lie within the referenced paid layer. All three
controls use the same completed host tree and the same archive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted Equiv.Perm

abbrev N_degreeTwoProjectedHostReads := natBitEncoding
abbrev B_degreeTwoProjectedHostReads := boolBitEncoding
abbrev Mark_degreeTwoProjectedHostReads := liveHostProjectorMarkBits
abbrev Marks_degreeTwoProjectedHostReads := listBitEncoding Mark_degreeTwoProjectedHostReads
abbrev DegreeTwoProjectedHostReads.Step := fieldedCheckerboardStepBits
open DegreeTwoProjectedHostReads
abbrev DegreeTwoProjectedHostReads.LocalRow := listBitEncoding projectedHostLocalInstructionBits
abbrev DegreeTwoProjectedHostReads.Archive := listBitEncoding LocalRow
abbrev State_degreeTwoProjectedHostReads := prodBitEncoding Archive LocalRow
private abbrev Query := prodBitEncoding N_degreeTwoProjectedHostReads Mark_degreeTwoProjectedHostReads
abbrev Context_degreeTwoProjectedHostReads := prodBitEncoding Archive N_degreeTwoProjectedHostReads
abbrev DegreeTwoProjectedHostReads.Tape := listBitEncoding projectedHostTokenBits
abbrev DegreeTwoProjectedHostReads.Read := prodBitEncoding projectedHostCornerReadBits (listBitEncoding Tape)
abbrev DegreeTwoProjectedHostReads.Result := optionBitEncoding Read
abbrev Row_degreeTwoProjectedHostReads := prodBitEncoding Mark_degreeTwoProjectedHostReads Result
abbrev Rows_degreeTwoProjectedHostReads := listBitEncoding Row_degreeTwoProjectedHostReads

/-- Read the original dart and its printed shore as a projector mark. -/
def originalProjectedHostMarkProgram : Program ℕ LiveHostProjectorMark N_degreeTwoProjectedHostReads Mark_degreeTwoProjectedHostReads :=
  ((ofFiniteDomain B_degreeTwoProjectedHostReads B_degreeTwoProjectedHostReads Bool.not).comp parity).fanout (Program.identity N_degreeTwoProjectedHostReads)

/-- The enquiry order is the printed positive cut: incoming,
centre, following. The resolved host keeps its own cyclic order. -/
def degreeTwoProjectedControlMarksProgram : Program FieldedCheckerboardStep (List LiveHostProjectorMark) Step
    Marks_degreeTwoProjectedHostReads := by
  let mark (reader : Program FieldedCheckerboardStep ℕ Step N_degreeTwoProjectedHostReads) := originalProjectedHostMarkProgram.comp reader
  let a := mark degreeTwoStepAnchorProgram
  let z := mark ((projectFirst N_degreeTwoProjectedHostReads N_degreeTwoProjectedHostReads).comp degreeTwoStepRootCutsProgram)
  let b := mark degreeTwoStepFollowingHostProgram
  let last := (singletonFramedList Mark_degreeTwoProjectedHostReads).comp b
  exact (consFramedList Mark_degreeTwoProjectedHostReads).comp (a.fanout ((consFramedList Mark_degreeTwoProjectedHostReads).comp (z.fanout last)))

/-- The input of the projected host reads. -/
abbrev DegreeTwoProjectedHostInput :=
  FieldedCheckerboardStep × (List (List ProjectedHostLocalInstruction) × List ProjectedHostLocalInstruction)

/-- A control read: a mark and an optional read. -/
abbrev DegreeTwoProjectedControlRead := LiveHostProjectorMark × Option ProjectedArchiveCornerRead

def openNamedControl :
    Program ((List (List ProjectedHostLocalInstruction) × ℕ) × LiveHostProjectorMark)
      DegreeTwoProjectedControlRead (prodBitEncoding Context_degreeTwoProjectedHostReads Mark_degreeTwoProjectedHostReads) Row_degreeTwoProjectedHostReads := by
  let packet := projectFirst Context_degreeTwoProjectedHostReads Mark_degreeTwoProjectedHostReads
  let archives := (projectFirst Archive N_degreeTwoProjectedHostReads).comp packet
  let owner := (projectSecond Archive N_degreeTwoProjectedHostReads).comp packet
  let mark := projectSecond Context_degreeTwoProjectedHostReads Mark_degreeTwoProjectedHostReads
  exact mark.fanout (projectedHostArchiveCornerReopenProgram.comp (archives.fanout (owner.fanout mark)))

/-- Resolve the three actual named controls in the entire live
projected product. The appended read row is an input to the
resolver at the next index of the supplied archive. -/
def degreeTwoProjectedHostReadsProgram :
    Program DegreeTwoProjectedHostInput (List DegreeTwoProjectedControlRead) (prodBitEncoding Step State_degreeTwoProjectedHostReads) Rows_degreeTwoProjectedHostReads := by
  let current := projectSecond Step State_degreeTwoProjectedHostReads
  let before := (projectFirst Archive LocalRow).comp current
  let chosen := (projectSecond Archive LocalRow).comp current
  let atOwner := (lengthFramedList LocalRow).comp before
  let new := (singletonFramedList LocalRow).comp chosen
  let archives := (appendFramedList LocalRow).comp (before.fanout new)
  let marks := degreeTwoProjectedControlMarksProgram.comp (projectFirst Step State_degreeTwoProjectedHostReads)
  exact (retainedWordRow openNamedControl).comp ((archives.fanout atOwner).fanout marks)

/-- The numerical read of one named control keeps the original
leaf, every containing operation and every full sibling. -/
def DegreeTwoProjectedControlRead.Placed (tree : ProjectedHostTree) (item : DegreeTwoProjectedControlRead) : Prop :=
  ∃ (context : ProjectedHostCornerContext) (read : ProjectedHostCornerRead),
    item.2 = some (read,context.siblings.map FixedRecordTree.postorder) ∧
    tree = context.atMark item.1 ∧ read.1 = (context.code.1,1) ∧
    tree.postorder[read.1.1]? = some (.inl (some (.inr item.1),context.leafChoices)) ∧
    ∀ frame ∈ read.2, ProjectedHostCornerContext.OriginalParent tree.postorder frame

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepAnchorProgram degreeTwoStepFollowingHostProgram degreeTwoStepRootCutsProgram

end SymPlGH.Record
