module

public import SymPlGH.Source.Numeric.NumericSweptContactFoldCost

/-!
# Write all pre-fusion wire cuts and their original gate addresses

Each written contact uses the next two entries of the original
numbered prefix. The finite reader retains both gate coordinates
in the same chronological row order as the table updates.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

/-- The issued contacts and the complete edited rotation and mate tables. -/
abbrev NumericSweptContactOutput := List NumericSweptIssuedContact × NumericCheckerboardMap

abbrev NumericSweptContactFoldProgram.N := natBitEncoding
open NumericSweptContactFoldProgram
abbrev NumericSweptContactFoldProgram.Pair := prodBitEncoding N N
abbrev NumericSweptContactFoldProgram.Map := numericCheckerboardMapBits
private abbrev State := numericSweptWireContactStateBits
abbrev NumericSweptContactFoldProgram.Row := numericSweptWireContactRowBits
abbrev NumericSweptContactFoldProgram.Job := numericSweptWireContactJobBits
abbrev NumericSweptContactFoldProgram.Issued := numericSweptIssuedContactBits
abbrev IssuedInput := prodBitEncoding N (prodBitEncoding N Job)
abbrev NumericSweptContactFoldProgram.Input := prodBitEncoding Map (listBitEncoding Row)
abbrev NumericSweptContactFoldProgram.Output := prodBitEncoding (listBitEncoding Issued) Map

/-- Each job issues the two fresh flags determined by its actual
position and the gate address kept in the original row. -/
def numericSweptIssuedContacts (base : ℕ) (jobs : List NumericSweptWireContactJob) :
    List NumericSweptIssuedContact :=
  jobs.mapIdx fun i job => ((base+2*i,base+2*i+1),job.2)

noncomputable def numericSweptIssuedCellProgram :
    Program (ℕ × (ℕ × NumericSweptWireContactJob)) NumericSweptIssuedContact IssuedInput Issued := by
  let base := projectFirst N (prodBitEncoding N Job)
  let cell := projectSecond N (prodBitEncoding N Job)
  let index := (projectFirst N Job).comp cell
  let job := (projectSecond N Job).comp cell
  let gate := (projectSecond (prodBitEncoding boolBitEncoding N) Pair).comp job
  let offset := add.comp (index.fanout index)
  let first := add.comp (base.fanout offset)
  exact (first.fanout (successor.comp first)).fanout gate

@[simp] theorem numericSweptIssuedCellProgram_run (base i : ℕ) (job : NumericSweptWireContactJob) :
    numericSweptIssuedCellProgram.run (base,(i,job)) = ((base+2*i,base+2*i+1),job.2) := by
  simp [numericSweptIssuedCellProgram,two_mul]

noncomputable def numericSweptIssuedContactsProgram :
    Program (ℕ × List NumericSweptWireContactJob) (List NumericSweptIssuedContact)
      (prodBitEncoding N (listBitEncoding Job)) (listBitEncoding Issued) :=
  indexedRetainedWordRow numericSweptIssuedCellProgram

@[simp] theorem numericSweptIssuedContactsProgram_run (base : ℕ) (jobs : List NumericSweptWireContactJob) :
    numericSweptIssuedContactsProgram.run (base,jobs) = numericSweptIssuedContacts base jobs := by
  simp [numericSweptIssuedContactsProgram,numericSweptIssuedContacts,indexedRetainedWordRow_run]

/-- Encode all original wire rows, then pay their threaded table
updates and the exact finite contact ledger. -/
noncomputable def numericSweptContactProgram :
    Program (NumericCheckerboardMap × List NumericSweptWireContactRow) NumericSweptContactOutput
      Input Output := by
  let map := projectFirst Map (listBitEncoding Row)
  let rows := projectSecond Map (listBitEncoding Row)
  let jobs := numericSweptContactJobsProgram.comp rows
  let width := (lengthFramedList N).comp ((projectFirst (listBitEncoding N) (listBitEncoding N)).comp map)
  let ledger := numericSweptIssuedContactsProgram.comp (width.fanout jobs)
  let source := map.fanout (constant Input N 0)
  let tables := numericSweptContactFoldProgram.comp (source.fanout jobs)
  exact ledger.fanout ((projectFirst Map N).comp tables)

/-- The contact program folds the contact insertion over the rows. -/
@[simp] theorem numericSweptContactProgram_run (map : NumericCheckerboardMap)
    (rows : List NumericSweptWireContactRow) :
    numericSweptContactProgram.run (map,rows) =
      (numericSweptIssuedContacts map.1.length (numericSweptContactJobs rows),
        (numericSweptContactFold (map,0) rows).1) := by
  simp only [numericSweptContactProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,constant_run,lengthFramedList_run,numericSweptContactJobsProgram_run,
    numericSweptIssuedContactsProgram_run,numericSweptContactFoldProgram_run,numericSweptContactFold_eq_jobs]

end SymPlGH.Source
