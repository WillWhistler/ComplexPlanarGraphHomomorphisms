module

public import SymPlGH.Problem.Terminal.TerminalProjectedRootTapes
public import SymPlGH.Problem.Projected.ProjectedHostRootValue
public import SymPlGH.Problem.Terminal.TerminalHostLedger

/-!
# Run the paid terminal grouping on the resolved projected host

The current terminal cut supplies the two original COPY contours.
The caller supplies the already selected resolved live row. The
old grouped word program then reads the substituted local tape
at the original addresses and pays the same terminal price.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut
open Matrix SymPlGH.Record.SavedHostTree

abbrev N_terminalProjectedGrouping := natBitEncoding
abbrev Names_terminalProjectedGrouping := listBitEncoding N_terminalProjectedGrouping
abbrev TerminalProjectedGrouping.Local := selectedHostRecipeInputBits
open TerminalProjectedGrouping
abbrev TerminalProjectedGrouping.Store := hostOccurrenceStorageBits
abbrev TerminalProjectedGrouping.Binds := listBitEncoding hostPassageBindingBits
abbrev Roots_terminalProjectedGrouping := rootFringeDirectoryBits
abbrev Data_terminalProjectedGrouping := prodBitEncoding liveHostSlotDirectoryBits
  (prodBitEncoding (prodBitEncoding Names_terminalProjectedGrouping (listBitEncoding Names_terminalProjectedGrouping)) (prodBitEncoding Names_terminalProjectedGrouping Names_terminalProjectedGrouping))
abbrev TerminalProjectedGrouping.Ctx := terminalProjectedRootInputBits
abbrev TerminalProjectedGrouping.Projected := listBitEncoding projectedHostTokenBits
abbrev TerminalProjectedGrouping.Tape := listBitEncoding archivedHostTokenBits
abbrev TerminalProjectedGrouping.WordState := prodBitEncoding groupedWordStateBits Names_terminalProjectedGrouping
abbrev TerminalProjectedGrouping.Bound := prodBitEncoding Ctx Projected

/-- The input of the terminal projected grouping: the grouped word state with its row, and the root
    input with the projected tape. -/
abbrev TerminalProjectedGroupingInput :=
  (GroupedWordState × List ℕ) × (TerminalProjectedRootInput × List ProjectedHostToken)

/-- Reuse the paid word-grouping client after substituting the
two actual decorated roots into the selected projected tape. -/
def terminalProjectedGroupingProgram : Program TerminalProjectedGroupingInput
    ((AddressedWord × (ℕ × ℕ)) × List ℕ) (prodBitEncoding WordState Bound) sortedFringeGroupedStateBits := by
  let old := projectFirst WordState Bound
  let data := projectSecond WordState Bound
  let ctx := (projectFirst Ctx Projected).comp data
  let source := (projectFirst Local Data_terminalProjectedGrouping).comp ctx
  let state := (projectSecond rootRosterBits boundHostStateBits).comp
    ((projectSecond (prodBitEncoding fieldedCheckerboardStepBits N_terminalProjectedGrouping)
        (prodBitEncoding rootRosterBits boundHostStateBits)).comp source)
  let storage := (projectFirst Store boundHostRosterBits).comp state
  let dir := (projectFirst Roots_terminalProjectedGrouping Binds).comp storage
  let handles := (projectFirst Names_terminalProjectedGrouping (listBitEncoding boolBitEncoding)).comp dir
  let prepared := (projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).comp data
  let words := (projectFirst groupedWordStateBits Names_terminalProjectedGrouping).comp old
  let strips := (projectSecond groupedWordStateBits Names_terminalProjectedGrouping).comp old
  let empty : SavedHostTree := .leaf none []
  exact archivedHostGroupedProgram.comp ((words.fanout (handles.fanout strips)).fanout
    (prepared.fanout (constant (prodBitEncoding WordState Bound) Tape empty.postorder)))

/-- The projected grouping program runs the archived host grouping on the row with its roots
    substituted, starting from the vacant tree. -/
theorem terminalProjectedGroupingProgram_run (words : GroupedWordState) (stripRoots : List ℕ)
    (input : TerminalProjectedRootInput) (row : List ProjectedHostToken) :
    let vacant : SavedHostTree := .leaf none []
    terminalProjectedGroupingProgram.run ((words,stripRoots),input,row) = archivedHostGroupedProgram.run
      ((words,input.1.2.2.1.1.1,stripRoots),
        (projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).run (input, row),
            vacant.postorder) := by
  simp only [terminalProjectedGroupingProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, constant_run]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "h" => PlacedCheckerboardSource.matrix (sources one)
local notation "readStrip" => NativeArchivedHostStrip.archiveStrip ∘ directory
local notation "ReadFringe" => originalRead L V fringe
local notation
    "EvalSaved" => LayeredHostProduct.value readStrip (Prod.fst ∘ Prod.snd : ArchivedHostFringe → Bool) ReadFringe

end SymPlGH.Record
