module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRootRead
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldRead

/-!
# Apply the complete measured fan fold and graft the roots

A single run passes the final word and both path banks directly
to the numbered successor. The graft retains its original paid
handles and the actual live corner bindings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonStackFanFoldRoot := natBitEncoding
abbrev Group_blackBigonStackFanFoldRoot := prodBitEncoding N_blackBigonStackFanFoldRoot N_blackBigonStackFanFoldRoot
abbrev State_blackBigonStackFanFoldRoot := boundHostStateBits
abbrev BlackBigonStackFanFoldRoot.Layouts := liveHostSlotDirectoryBits
open BlackBigonStackFanFoldRoot
abbrev Row_blackBigonStackFanFoldRoot := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_blackBigonStackFanFoldRoot := listBitEncoding Row_blackBigonStackFanFoldRoot
abbrev BlackBigonStackFanFoldRoot.Banks := prodBitEncoding Rows_blackBigonStackFanFoldRoot Rows_blackBigonStackFanFoldRoot
abbrev Before_blackBigonStackFanFoldRoot := prodBitEncoding State_blackBigonStackFanFoldRoot (prodBitEncoding Banks Layouts)
abbrev BlackBigonStackFanFoldRoot.Outer := blackBigonStackFanOuterStateBits
abbrev Budget := prodBitEncoding unaryNatBitEncoding Outer
abbrev BlackBigonStackFanFoldRoot.Commands := listBitEncoding blackBigonStackFanCommandBits
abbrev BlackBigonStackFanFoldRoot.Fold := prodBitEncoding Budget Commands
abbrev Cut_blackBigonStackFanFoldRoot := prodBitEncoding Group_blackBigonStackFanFoldRoot Before_blackBigonStackFanFoldRoot
abbrev Input_blackBigonStackFanFoldRoot := prodBitEncoding Fold Cut_blackBigonStackFanFoldRoot
abbrev Output_blackBigonStackFanFoldRoot := optionBitEncoding blackBigonStackFanRootOutputBits

/-- The input of the fan fold with root grafting. -/
abbrev BlackBigonStackFanFoldRootInput := ((ℕ × BlackBigonStackFanOuterState) × List BlackBigonStackFanCommand) ×
  ((ℕ × ℕ) × (BoundHostState × ((List (List ProjectedHostLocalInstruction) ×
    List (List ProjectedHostLocalInstruction)) × LiveHostSlotDirectory)))

/-- Use the actual folded state as the input of the shared root graft. -/
def blackBigonStackFanFoldRootProgram : Program BlackBigonStackFanFoldRootInput
    (Option BlackBigonStackFanRootOutput) Input_blackBigonStackFanFoldRoot Output_blackBigonStackFanFoldRoot := by
  let run := blackBigonStackFanOuterFoldProgram.comp (projectFirst Fold Cut_blackBigonStackFanFoldRoot)
  let folded := (projectSecond unaryNatBitEncoding Outer).comp run
  let root := projectSecond Fold Cut_blackBigonStackFanFoldRoot
  let groups := (projectFirst Group_blackBigonStackFanFoldRoot Before_blackBigonStackFanFoldRoot).comp root
  let before := (projectSecond Group_blackBigonStackFanFoldRoot Before_blackBigonStackFanFoldRoot).comp root
  exact blackBigonStackFanRootProgram.comp ((folded.fanout groups).fanout before)

attribute [local irreducible] blackBigonStackFanOuterFoldProgram blackBigonStackFanRootProgram

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {grouped : WordDag ℕ n} {ports : ℕ → PortRow R}
  {initial : BlackBigonStackFanCarry} {directory : ℕ → NativeArchivedHostStrip grouped ports sources one} {cuts : ℕ}

end SymPlGH.Record
