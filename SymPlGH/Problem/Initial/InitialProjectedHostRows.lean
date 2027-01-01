module

public import SymPlGH.Problem.Terminal.TerminalProjectedFringeCensus
public import SymPlGH.Problem.Degree.DegreeTwoProjectedHostReads
public import SymPlGH.Problem.BoundHostArchiveCensus
public import SymPlGH.Problem.Initial.InitialBoundHostContours
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Projected live host rows at the original numbered cut

Each entrance row uses the same original face and base as the
physical socket roster. The product reads the inverse face order.
Its tokens name the original projectors, with no saved owners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

abbrev N_initialProjectedHostRows := natBitEncoding
abbrev Mark_initialProjectedHostRows := liveHostProjectorMarkBits
abbrev Leaf_initialProjectedHostRows := projectedHostLeafBits
abbrev S_initialProjectedHostRows := checkerboardSocketPairBits
abbrev InitialProjectedHostRows.Sites := listBitEncoding S_initialProjectedHostRows
open InitialProjectedHostRows
abbrev InitialProjectedHostRows.Token := projectedHostTokenBits
abbrev InitialProjectedHostRows.Inst := projectedHostLocalInstructionBits
abbrev Row_initialProjectedHostRows := listBitEncoding Inst
abbrev Rows_initialProjectedHostRows := listBitEncoding Row_initialProjectedHostRows
abbrev InitialProjectedHostRows.Hints := listBitEncoding unitBitEncoding
abbrev ProductToken : ProjectedHostToken := .inr (.inr ((),[]))
abbrev UnitToken : ProjectedHostToken := .inl (none,[])

def projectorInstructionProgram : Program CheckerboardSocketPair ProjectedHostLocalInstruction S_initialProjectedHostRows Inst := by
  let flag := projectFirst N_initialProjectedHostRows (prodBitEncoding physicalRootPortBits physicalRootPortBits)
  let mark := originalProjectedHostMarkProgram.comp flag
  let leaf := (optionSome Leaf_initialProjectedHostRows).comp ((sumInr archivedHostFringeBits Mark_initialProjectedHostRows).comp mark)
  let tag := sumInl (prodBitEncoding (optionBitEncoding Leaf_initialProjectedHostRows) Hints)
    (sumBitEncoding (prodBitEncoding N_initialProjectedHostRows Hints) (prodBitEncoding unitBitEncoding Hints))
  exact (sumInl Token N_initialProjectedHostRows).comp (tag.comp (leaf.fanout (constant S_initialProjectedHostRows Hints [])))

/-- Keep the original base and reverse the rest of the face
before writing the literal projected product. -/
def initialProjectedHostRowProgram : Program (List CheckerboardSocketPair)
    (List ProjectedHostLocalInstruction) Sites Row_initialProjectedHostRows := by
  let base := (takeFramedList S_initialProjectedHostRows).comp ((constant Sites N_initialProjectedHostRows 1).fanout (Program.identity Sites))
  let tail := (reverseFramedList S_initialProjectedHostRows).comp (dropFirstFramedList S_initialProjectedHostRows)
  let inverse := (appendFramedList S_initialProjectedHostRows).comp (base.fanout tail)
  let corners := (mapFramedList projectorInstructionProgram).comp inverse
  let products := (mapFramedList (constant S_initialProjectedHostRows Inst (.inl ProductToken))).comp inverse
  let finish := (consFramedList Inst).comp ((constant Sites Inst (.inl UnitToken)).fanout products)
  exact (appendFramedList Inst).comp (corners.fanout finish)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_initialProjectedHostRows := FieldedNonzeroConnectedInput D.residuePalette
abbrev InputBits_initialProjectedHostRows := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input_initialProjectedHostRows D) := x.val.val.val.val.graph
private abbrev source (x : Input_initialProjectedHostRows D) := publicBlockFaceMap (graph D x)
private abbrev faces (x : Input_initialProjectedHostRows D) := ((fieldedCheckerboardInitialRosterProgram D.residuePalette).run x).2.2.2

/-- Compile the literal initial projected rows in physical host
roster order, using the actual printed original socket names. -/
def framedInitialProjectedHostRowsProgram : Program (Input_initialProjectedHostRows D)
    (List (List ProjectedHostLocalInstruction)) (InputBits_initialProjectedHostRows D) Rows_initialProjectedHostRows := by
  let heads := checkerboardInitialRootBits D.presentation
  let roots := listBitEncoding heads
  let hosts := prodBitEncoding Sites (listBitEncoding Sites)
  let signed := prodBitEncoding Sites hosts
  let roster := (projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits D.presentation)).comp
    (fieldedCheckerboardInitialRosterProgram D.residuePalette)
  let all := (projectSecond Sites hosts).comp ((projectSecond (prodBitEncoding roots roots) signed).comp roster)
  let words := (consFramedList Sites).comp
    (((projectFirst Sites (listBitEncoding Sites)).comp all).fanout
      ((projectSecond Sites (listBitEncoding Sites)).comp all))
  exact (mapFramedList initialProjectedHostRowProgram).comp words

attribute [local irreducible] publicBoundaryDiscMap framedInitialBoundHostStateProgram
  fieldedCheckerboardInitialRosterProgram

attribute [local irreducible] framedInitialProjectedHostRowsProgram
  fieldedEvenCheckerboardSchedulePrefix computedCheckerboardBit

section

attribute [local semireducible] fieldedCheckerboardInitialRosterProgram

end

end SymPlGH.Record
