module

public import SymPlGH.Source.Numeric.NumericSweptContactInsert
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Follow the forward flag between the contacts of one original wire

The first contact of each row reads its original source. Each
later contact uses the forward flag issued at the preceding cut.
The gate addresses remain in their supplied traversal order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Original directed source flag and the chronological contact addresses. -/
abbrev NumericSweptWireContactRow := ℕ × List SweptWireAddress

/-- A first-contact bit and its old source, followed by the original gate. -/
abbrev NumericSweptWireContactJob := (Bool × ℕ) × SweptWireAddress

/-- The two printed table columns and the active forward flag. -/
abbrev NumericSweptWireContactState := NumericCheckerboardMap × ℕ

/-- The two flags of one issued contact and its original gate. -/
abbrev NumericSweptIssuedContact := (ℕ × ℕ) × SweptWireAddress

abbrev NumericSweptWireContactRows.N := natBitEncoding
open NumericSweptWireContactRows
abbrev NumericSweptWireContactRows.B := boolBitEncoding
abbrev NumericSweptWireContactRows.Pair := prodBitEncoding N N
abbrev NumericSweptWireContactRows.Map := numericCheckerboardMapBits
abbrev NumericSweptWireContactRows.Gates := listBitEncoding Pair

/-- The bit encoding of contact rows: a wire and its gates. -/
abbrev numericSweptWireContactRowBits : BitEncoding NumericSweptWireContactRow :=
  prodBitEncoding N Gates

/-- The bit encoding of contact jobs. -/
abbrev numericSweptWireContactJobBits : BitEncoding NumericSweptWireContactJob :=
  prodBitEncoding (prodBitEncoding B N) Pair

/-- The bit encoding of contact states: a map and a counter. -/
abbrev numericSweptWireContactStateBits : BitEncoding NumericSweptWireContactState :=
  prodBitEncoding Map N

/-- The bit encoding of issued contacts. -/
abbrev numericSweptIssuedContactBits : BitEncoding NumericSweptIssuedContact :=
  prodBitEncoding Pair Pair

abbrev NumericSweptWireContactRows.Row := numericSweptWireContactRowBits
abbrev NumericSweptWireContactRows.Job := numericSweptWireContactJobBits
abbrev NumericSweptWireContactRows.State := numericSweptWireContactStateBits
abbrev NumericSweptWireContactRows.Issued := numericSweptIssuedContactBits

/-- Print a wire's work in traversal order. Only the first entry
names the original source as the active flag. -/
def numericSweptWireJobs (row : NumericSweptWireContactRow) : List NumericSweptWireContactJob :=
  row.2.mapIdx fun i gate => ((decide (i = 0),row.1),gate)

/-- A wire with no contacts has no jobs. -/
@[simp] theorem numericSweptWireJobs_empty (start : ℕ) :
    numericSweptWireJobs (start,[]) = [] := rfl

/-- A wire row has one job per gate. -/
@[simp] theorem numericSweptWireJobs_length (row : NumericSweptWireContactRow) :
    (numericSweptWireJobs row).length = row.2.length := by
  simp [numericSweptWireJobs]

abbrev RowCell := prodBitEncoding N (prodBitEncoding N Pair)

noncomputable def numericSweptWireJobCellProgram :
    Program (ℕ × (ℕ × SweptWireAddress)) NumericSweptWireContactJob RowCell Job := by
  let src := projectFirst N (prodBitEncoding N Pair)
  let indexGate := projectSecond N (prodBitEncoding N Pair)
  let index := (projectFirst N Pair).comp indexGate
  let gate := (projectSecond N Pair).comp indexGate
  let first := equal.comp (index.fanout (constant RowCell N 0))
  exact (first.fanout src).fanout gate

@[simp] theorem numericSweptWireJobCellProgram_run (src i : ℕ) (gate : SweptWireAddress) :
    numericSweptWireJobCellProgram.run (src,(i,gate)) = ((decide (i = 0),src),gate) := by
  simp [numericSweptWireJobCellProgram]

noncomputable def numericSweptWireJobsProgram :
    Program NumericSweptWireContactRow (List NumericSweptWireContactJob) Row (listBitEncoding Job) :=
  indexedRetainedWordRow numericSweptWireJobCellProgram

private theorem numericSweptWireJobsProgram_run (row : NumericSweptWireContactRow) :
    numericSweptWireJobsProgram.run row = numericSweptWireJobs row := by
  rcases row with ⟨src,gates⟩
  simp only [numericSweptWireJobsProgram,indexedRetainedWordRow_run,numericSweptWireJobCellProgram_run,
    numericSweptWireJobs]

/-- Concatenate the original wire contact rows, keeping every gate address. -/
def numericSweptContactJobs (rows : List NumericSweptWireContactRow) : List NumericSweptWireContactJob :=
  (rows.map numericSweptWireJobs).flatten

/-- The program flattening the contact rows into one list of jobs. -/
noncomputable def numericSweptContactJobsProgram :
    Program (List NumericSweptWireContactRow) (List NumericSweptWireContactJob)
      (listBitEncoding Row) (listBitEncoding Job) :=
  (flattenFramedList Job).comp (mapFramedList numericSweptWireJobsProgram)

/-- The program computes the contact jobs. -/
@[simp] theorem numericSweptContactJobsProgram_run (rows : List NumericSweptWireContactRow) :
    numericSweptContactJobsProgram.run rows = numericSweptContactJobs rows := by
  simp only [numericSweptContactJobsProgram,Program.comp_run,mapFramedList_run,flattenFramedList_run,
    numericSweptContactJobs]
  congr 1
  apply congrArg (fun f => rows.map f)
  exact funext numericSweptWireJobsProgram_run

/-- The active flag of this cut is either its original start or
the preceding fresh forward arm. -/
def numericSweptContactJobSource (state : NumericSweptWireContactState) (job : NumericSweptWireContactJob) : ℕ :=
  if job.1.1 then job.1.2 else state.2

/-- One contact step: insert the contact of the job into the map rows. -/
def numericSweptWireContactStep (state : NumericSweptWireContactState) (job : NumericSweptWireContactJob) :
    NumericSweptWireContactState :=
  let out := numericSweptContactInsert state.1 (numericSweptContactJobSource state job,job.2)
  (out.2,out.1.1.2)

abbrev NumericSweptWireContactRows.StepInput := prodBitEncoding State Job

/-- The program performing one contact step. -/
noncomputable def numericSweptWireContactStepProgram :
    Program (NumericSweptWireContactState × NumericSweptWireContactJob) NumericSweptWireContactState
      StepInput State := by
  let state := projectFirst State Job
  let job := projectSecond State Job
  let old := (projectFirst Map N).comp state
  let active := (projectSecond Map N).comp state
  let mark := (projectFirst (prodBitEncoding B N) Pair).comp job
  let gate := (projectSecond (prodBitEncoding B N) Pair).comp job
  let first := (projectFirst B N).comp mark
  let start := (projectSecond B N).comp mark
  let source := (selectByBool N).comp (first.fanout (start.fanout active))
  let out := numericSweptContactInsertProgram.comp (old.fanout (source.fanout gate))
  let tables := (projectSecond Issued Map).comp out
  let issued := (projectFirst Issued Map).comp out
  let pair := (projectFirst Pair Pair).comp issued
  exact tables.fanout ((projectSecond N N).comp pair)

/-- The program computes one contact step. -/
@[simp] theorem numericSweptWireContactStepProgram_run
    (state : NumericSweptWireContactState) (job : NumericSweptWireContactJob) :
    numericSweptWireContactStepProgram.run (state,job) = numericSweptWireContactStep state job := by
  simp [numericSweptWireContactStepProgram,numericSweptWireContactStep,numericSweptContactJobSource]

/-- Each contact step reaches the next forward flag and updates
both columns by the same two entries. -/
theorem numericSweptWireContactStep_lengths
    (state : NumericSweptWireContactState) (job : NumericSweptWireContactJob) :
    let next := numericSweptWireContactStep state job
    next.1.1.length = state.1.1.length+2 ∧ next.1.2.length = state.1.2.length+2 ∧
      next.2 = state.1.1.length+1 := by
  simp [numericSweptWireContactStep,numericSweptContactInsert]

end SymPlGH.Source
