module

public import SymPlGH.Problem.Initial.InitialNativeSitePorts
public import SymPlGH.Problem.Initial.InitialLeftMirrorLabels
public import SymPlGH.Problem.Initial.InitialRightSignedArmRoster
public import SymPlGH.Problem.Initial.InitialLeftSiteMarkedPacket

/-!
# Select the original left signed arms in the mirrored source convention

The same counted arm program reads the original left rows, with the
mirror of global source one at the end of the whole carry word.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData.RightEntranceCarriers
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

abbrev N_initialLeftSignedArmRoster := natBitEncoding
abbrev Flag_initialLeftSignedArmRoster := exteriorSiteFlagBits
abbrev Root_initialLeftSignedArmRoster := checkerboardInitialRootBits D.presentation
abbrev InitialLeftSignedArmRoster.Roots := listBitEncoding (Root_initialLeftSignedArmRoster D)
open InitialLeftSignedArmRoster
abbrev Sockets_initialLeftSignedArmRoster := listBitEncoding (prodBitEncoding Flag_initialLeftSignedArmRoster (listBitEncoding checkerboardSocketAddressBits))
abbrev Mark_initialLeftSignedArmRoster := listBitEncoding (valueBitEncoding D.presentation.field.toValueCodecPresentation)

def originalFlagsProgram : Program (CheckerboardInitialRoot D.presentation) (List ExteriorSiteFlag)
    (Root_initialLeftSignedArmRoster D) (listBitEncoding Flag_initialLeftSignedArmRoster) :=
  let control := projectFirst checkerboardSiteSocketControlBits (Mark_initialLeftSignedArmRoster D)
  let rows := (projectFirst Sockets_initialLeftSignedArmRoster (listBitEncoding N_initialLeftSignedArmRoster)).comp control
  (mapFramedList (projectFirst Flag_initialLeftSignedArmRoster (listBitEncoding checkerboardSocketAddressBits))).comp rows

private theorem originalFlagsProgram_run (negative : List ℕ) (row : CheckerboardSiteControl)
    (product : List D.presentation.field.K) :
    (originalFlagsProgram D).run (checkerboardSiteSocketControl negative row,product) = row.1 := by
  simp only [originalFlagsProgram, Program.comp_run, projectFirst_run, mapFramedList_run, checkerboardSiteSocketControl,
      List.map_map]
  exact List.map_id _

variable (wide : 1 < period) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)

local notation "base" => leftMirrorBase wide divides

/-- Print the actual original left occurrence and its mirrored
carry numeral from the original numbered fielded input. -/
def fieldedInitialLeftSignedArmRosterProgram : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (List (List (ExteriorSiteFlag × ℕ))) (fieldedNonzeroConnectedInputBits D.residuePalette)
    (listBitEncoding (listBitEncoding (prodBitEncoding Flag_initialLeftSignedArmRoster N_initialLeftSignedArmRoster))) :=
  let initial := fieldedCheckerboardInitialRosterProgram D.residuePalette
  let fields := (projectSecond fieldedCheckerboardInitialRowsBits
      (checkerboardInitialRosterBits D.presentation)).comp initial
  let sides := (projectFirst (prodBitEncoding (Roots D) (Roots D)) _).comp fields
  let left := (projectFirst (Roots D) (Roots D)).comp sides
  (mapFramedList ((rightSignedArmRosterProgram divides twoPower (base)).comp (originalFlagsProgram D))).comp left

/-- The initial left signed arm roster lists, for each left vertex `v`, the signed arm roster of
    the checkerboard printed site row of `.inl v`. -/
theorem fieldedInitialLeftSignedArmRosterProgram_exact (x : FieldedNonzeroConnectedInput D.residuePalette) :
    (fieldedInitialLeftSignedArmRosterProgram D wide divides twoPower).run x =
      List.ofFn fun v => (rightSignedArmRosterProgram divides twoPower (base)).run
        (checkerboardPrintedSiteRow x.val.val.val.val.graph (.inl v)) := by
  simp only [fieldedInitialLeftSignedArmRosterProgram,Program.comp_run,projectSecond_run,projectFirst_run]
  rw [fieldedCheckerboardInitialRosterProgram_left]
  rw [mapFramedList_run,List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  change ((rightSignedArmRosterProgram divides twoPower (base)).comp (originalFlagsProgram D)).run
    (checkerboardSiteSocketControl (publicNegativeRoster x.val.val.val.val.graph)
      (checkerboardPrintedSiteRow x.val.val.val.val.graph (.inl v),(x.val.val.val.val.leftMarks v).map Fin.val),_) = _
  rw [Program.comp_run,originalFlagsProgram_run]

variable (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "here" => (.inl v : PublicExteriorSite graph)
local notation "row" => checkerboardPrintedSiteRow graph here
local notation "m" => (checkerboardArmWord row).length
local notation "flags" => (checkerboardArmWord row).reverse
local notation "k" => (m-1)

private alias originalArmCount_pos := SymPlGH.Record.initialLeftSiteArmCount_pos

theorem InitialLeftSignedArmRoster.count : m = k+1 := by
  have positive := originalArmCount_pos D x v
  omega

/-- Name the literal old signed ribbon used at a printed left arm. -/
def initialLeftSiteSignedRail (j : Fin m) :
    PublicNegativeEdge graph (run).success × Bool :=
  initialNativeSiteSignedRail graph (run).success here k (count D x v) (finCongr (count D x v) j)

local notation "signed[" j "]" => initialLeftSiteSignedRail D x v j
local notation "flag[" j "]" => checkerboardArmAt graph (publicBlockEdgeDart graph (signed[j]).1.val (signed[j]).2)

/-- The costed left arm program prints the original directed cap
address and its mirrored source label at exactly that same index. -/
theorem fieldedInitialLeftSignedArmRosterProgram_at (j : Fin m) :
    (((fieldedInitialLeftSignedArmRosterProgram D wide divides twoPower).run x)[v.val]?).bind (·[j.val]?) =
      some (flag[j],(rightCarryNumber (rightTailArmLabel divides twoPower (base) m j)).val) := by
  rw [fieldedInitialLeftSignedArmRosterProgram_exact,List.getElem?_ofFn,dite_eq_left v.isLt,Option.bind_some]
  let i := (finCongr List.length_reverse.symm j : Fin (flags).length)
  have read := rightSignedArmRosterProgram_at divides twoPower (base) (row) i
  change ((rightSignedArmRosterProgram divides twoPower (base)).run (row))[j.val]? = _ at read
  have named : (flags).get i = flag[j] := by
    have exactFlag := initialNativeSiteSignedRail_printedFlag graph (run).success here k (count D x v)
      (finCongr (count D x v) j)
    exact (congrArg (flags).get (Fin.ext rfl)).trans exactFlag
  rw [read,named]
  have equal : rightTailArmLabel divides twoPower (base) (flags).length i = rightTailArmLabel divides twoPower (base) m j := by
    let select (n : ℕ) := if j.val+1 < n then
      (RightCarryLabel.tailSplitNode divides twoPower (base) n j.val).val.1 else
      RightCarryLabel.endsAt divides twoPower (base) 1
    change select (flags).length = select m
    exact congrArg select List.length_reverse
  rw [equal]

end SymPlGH.Record
