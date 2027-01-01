module

public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions

/-!
# Install the surviving degree-two host row at its original index

The inverse host order keeps the original following projector.
The moved interval is one reference to the new saved owner.
Old enclosing strips and complete exterior factors retain their
original local instructions and references.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_degreeTwoProjectedLiveRow := natBitEncoding
abbrev DegreeTwoProjectedLiveRow.Token := projectedHostTokenBits
open DegreeTwoProjectedLiveRow
abbrev DegreeTwoProjectedLiveRow.Inst := projectedHostLocalInstructionBits
abbrev Row_degreeTwoProjectedLiveRow := listBitEncoding Inst
abbrev DegreeTwoProjectedLiveRow.Factors := listBitEncoding Row_degreeTwoProjectedLiveRow
abbrev BeforeAfter := prodBitEncoding Row_degreeTwoProjectedLiveRow Row_degreeTwoProjectedLiveRow
abbrev Surround := prodBitEncoding (prodBitEncoding Factors Factors) BeforeAfter
abbrev DegreeTwoProjectedLiveRow.Names := prodBitEncoding N_degreeTwoProjectedLiveRow N_degreeTwoProjectedLiveRow
abbrev DegreeTwoProjectedLiveRow.Hints := listBitEncoding unitBitEncoding
abbrev DegreeTwoProjectedLiveRow.Mark := liveHostProjectorMarkBits
abbrev DegreeTwoProjectedLiveRow.Leaf := prodBitEncoding Mark Hints
abbrev Payload_degreeTwoProjectedLiveRow := prodBitEncoding Leaf Surround
abbrev Input_degreeTwoProjectedLiveRow := prodBitEncoding Names Payload_degreeTwoProjectedLiveRow

abbrev identityInstruction : ProjectedHostLocalInstruction := .inl (.inl (none,[]))
abbrev multiplyInstruction : ProjectedHostLocalInstruction := .inl (.inr (.inr ((),[])))

abbrev F_degreeTwoProjectedLiveRow : BitEncoding (Option ProjectedHostLeaf) := optionBitEncoding projectedHostLeafBits
abbrev DegreeTwoProjectedLiveRow.LeafToken := prodBitEncoding F_degreeTwoProjectedLiveRow Hints
abbrev DegreeTwoProjectedLiveRow.Branch := sumBitEncoding (prodBitEncoding N_degreeTwoProjectedLiveRow Hints) (prodBitEncoding unitBitEncoding Hints)

def retainedProjectorProgram : Program (LiveHostProjectorMark × List Unit)
    ProjectedHostLocalInstruction Leaf Inst :=
  let mark := (optionSome projectedHostLeafBits).comp
    ((sumInr archivedHostFringeBits Mark).comp (projectFirst Mark Hints))
  (sumInl Token N_degreeTwoProjectedLiveRow).comp ((sumInl LeafToken Branch).comp (mark.fanout (projectSecond Mark Hints)))

/-- The old live row index and fresh saved owner are separate.
All original local operands are retained around the changed cut. -/
abbrev DegreeTwoProjectedLiveRowInput :=
  (ℕ × ℕ) × ((LiveHostProjectorMark × List Unit) ×
    ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
      (List ProjectedHostLocalInstruction × List ProjectedHostLocalInstruction)))

/-- The program installing the surviving host row. -/
def degreeTwoProjectedLiveRowProgram : Program DegreeTwoProjectedLiveRowInput
    (ℕ × List ProjectedHostLocalInstruction) Input_degreeTwoProjectedLiveRow (prodBitEncoding N_degreeTwoProjectedLiveRow Row_degreeTwoProjectedLiveRow) := by
  let handles := projectFirst Names Payload_degreeTwoProjectedLiveRow
  let supplied := projectSecond Names Payload_degreeTwoProjectedLiveRow
  let retained := (projectFirst Leaf Surround).comp supplied
  let surround := (projectSecond Leaf Surround).comp supplied
  let factors := (projectFirst (prodBitEncoding Factors Factors) BeforeAfter).comp surround
  let outside := (projectSecond (prodBitEncoding Factors Factors) BeforeAfter).comp surround
  let kept := (singletonFramedList Inst).comp (retainedProjectorProgram.comp retained)
  let moved := (singletonFramedList Inst).comp ((sumInr Token N_degreeTwoProjectedLiveRow).comp ((projectSecond N_degreeTwoProjectedLiveRow N_degreeTwoProjectedLiveRow).comp handles))
  let near := (consFramedList Row_degreeTwoProjectedLiveRow).comp (kept.fanout
    ((consFramedList Row_degreeTwoProjectedLiveRow).comp (moved.fanout ((projectSecond Factors Factors).comp factors))))
  let body := (appendFramedList Row_degreeTwoProjectedLiveRow).comp (((projectFirst Factors Factors).comp factors).fanout near)
  let flat := (flattenFramedList Inst).comp body
  let endNodes := (mapFramedList (constant Row_degreeTwoProjectedLiveRow Inst multiplyInstruction)).comp body
  let finish := (consFramedList Inst).comp ((constant Input_degreeTwoProjectedLiveRow Inst identityInstruction).fanout endNodes)
  let product := (appendFramedList Inst).comp (flat.fanout finish)
  let tape := (appendFramedList Inst).comp (((projectFirst Row_degreeTwoProjectedLiveRow Row_degreeTwoProjectedLiveRow).comp outside).fanout
    ((appendFramedList Inst).comp (product.fanout ((projectSecond Row_degreeTwoProjectedLiveRow Row_degreeTwoProjectedLiveRow).comp outside))))
  exact ((projectFirst N_degreeTwoProjectedLiveRow N_degreeTwoProjectedLiveRow).comp handles).fanout tape

end SymPlGH.Record
