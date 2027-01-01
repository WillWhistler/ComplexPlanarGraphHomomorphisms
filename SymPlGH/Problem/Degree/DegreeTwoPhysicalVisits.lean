module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanLedger
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Cut the physical root word at the incoming incidence

The word of a decorated root has a port for each physical leaf.
The selected connector marks the beginning of the cyclic replay;
every other port, including every fringe, is read once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured

variable {Port : Type} [BEq Port] [LawfulBEq Port] (portBits : BitEncoding Port)

local notation "Ports" => listBitEncoding portBits
local notation "RootWords" => listBitEncoding Ports

/-- Test a marked occurrence in the exact root word. -/
def rootWordHasPortProgram :
    Program (Port × List Port) Bool (prodBitEncoding portBits Ports) boolBitEncoding :=
  lessThan.comp ((firstIndexFramedList portBits).fanout ((lengthFramedList portBits).comp (projectSecond portBits Ports)))

/-- The port test program decides whether a root word contains the port. -/
theorem rootWordHasPortProgram_run (atPort : Port) (word : List Port) :
    (rootWordHasPortProgram portBits).run (atPort,word) = decide (atPort ∈ word) := by
  simp only [rootWordHasPortProgram,Program.comp_run,Program.fanout_run,projectSecond_run,
    lessThan_run,firstIndexFramedList_run,lengthFramedList_run,List.idxOf_lt_length_iff]

/-- Read the first root at the marked occurrence, or the empty word if it is absent. -/
def rootWordContainingPortProgram : Program (Port × List (List Port))
    (List Port) (prodBitEncoding portBits RootWords) Ports := by
  let input := prodBitEncoding portBits RootWords
  let found := retainedFramedFilter input Ports (projectSecond portBits RootWords)
    ((rootWordHasPortProgram portBits).comp (((projectFirst portBits RootWords).comp (projectFirst input Ports)).fanout (projectSecond input Ports)))
  exact (selectFramedListGetD Ports []).comp ((constant input natBitEncoding 0).fanout found)

/-- The search program returns the first root word containing the port, or the empty word if there
    is none. -/
theorem rootWordContainingPortProgram_run (atPort : Port) (roots : List (List Port)) :
    (rootWordContainingPortProgram portBits).run (atPort,roots) = ((roots.filter fun word => decide (atPort ∈ word)).headD []) := by
  simp only [rootWordContainingPortProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    retainedFramedFilter_run,rootWordHasPortProgram_run,selectFramedListGetD_run,constant_run,
    List.headD_eq_head?_getD,List.head?_eq_getElem?]

/-- If exactly one root word contains the port, the search program returns that word. -/
theorem rootWordContainingPortProgram_at (atPort : Port) {roots : List (List Port)}
    {root : List Port} (found : root ∈ roots) (port : atPort ∈ root)
    (only : ∀ row ∈ roots, atPort ∈ row → row = root) :
    (rootWordContainingPortProgram portBits).run (atPort,roots) = root := by
  rw [rootWordContainingPortProgram_run]
  have existsPort : root ∈ roots.filter (fun word => decide (atPort ∈ word)) :=
    List.mem_filter.mpr ⟨found,decide_eq_true port⟩
  cases eq : roots.filter (fun word => decide (atPort ∈ word)) with
  | nil => simp [eq] at existsPort
  | cons first rest =>
    have ⟨seen,contains⟩ := List.mem_filter.mp (eq ▸ List.mem_cons_self)
    exact only first seen (of_decide_eq_true contains)

/-- Cut the old physical port cycle just after the indicated
connector. An absent connector gives an empty row. -/
def degreeTwoPhysicalVisitsProgram :
    Program (List Port × Port) (List Port) (prodBitEncoding Ports portBits) Ports := by
  let input := prodBitEncoding Ports portBits
  let row := projectFirst Ports portBits
  let scan := (firstIndexFramedList portBits).comp (swapProduct Ports portBits)
  let present := lessThan.comp (scan.fanout ((lengthFramedList portBits).comp row))
  let first := (takeFramedList portBits).comp (scan.fanout row)
  let last := (dropVariableFramedList portBits).comp ((successor.comp scan).fanout row)
  let visits := (appendFramedList portBits).comp (last.fanout first)
  exact (selectByBool Ports).comp (present.fanout (visits.fanout (constant input Ports [])))

/-- The visits program cuts the root word at the connector: it returns the part after the connector
    followed by the part before it, and the empty list when the connector does not occur. -/
theorem degreeTwoPhysicalVisitsProgram_run (ports : List Port) (connector : Port) :
    let cut := ports.idxOf connector
    (degreeTwoPhysicalVisitsProgram portBits).run (ports,connector) =
      if connector ∈ ports then ports.drop (cut+1) ++ ports.take cut else [] := by
  simp only [degreeTwoPhysicalVisitsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    firstIndexFramedList_run,swapProduct_run,lengthFramedList_run,lessThan_run,takeFramedList_run,
    dropVariableFramedList_run,successor_run,appendFramedList_run,selectByBool_run,constant_run,
    decide_eq_true_eq,List.idxOf_lt_length_iff]

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Scales" => prodBitEncoding L L

/-- The exact field correction uses the same emitted visit row. -/
def degreeTwoPhysicalCutLedgerProgram :
    Program ((List Port × Port) × (E × E)) (List Port × E)
      (prodBitEncoding (prodBitEncoding Ports portBits) Scales) (prodBitEncoding Ports L) :=
  (degreeTwoFanLedgerProgram portBits).comp ((degreeTwoPhysicalVisitsProgram portBits).mapFirst Scales)

end SymPlGH.Record
