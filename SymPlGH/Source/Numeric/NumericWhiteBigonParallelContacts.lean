module

public import SymPlGH.Source.Numeric.NumericSweptContactFoldProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Write the selected white-bigon contacts in host order

There is one old wire row per selected straddler. Its gate
address is retained at the same position in the paid ledger.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

abbrev NumericWhiteBigonParallelContacts.N := natBitEncoding
open NumericWhiteBigonParallelContacts
abbrev NumericWhiteBigonParallelContacts.Gate := prodBitEncoding N N
abbrev NumericWhiteBigonParallelContacts.Contact := numericSweptContactBits

/-- Turn each directed old occurrence and its physical gate
address into the single-cut row of the general contact writer. -/
def whiteBigonParallelWireRows (contacts : List NumericSweptContact) : List NumericSweptWireContactRow :=
  contacts.map (fun c => (c.1,[c.2]))

noncomputable def whiteBigonParallelRowProgram :
    Program NumericSweptContact NumericSweptWireContactRow Contact numericSweptWireContactRowBits :=
  (projectFirst N Gate).fanout ((singletonFramedList Gate).comp (projectSecond N Gate))

@[simp] theorem whiteBigonParallelRowProgram_run (c : NumericSweptContact) :
    whiteBigonParallelRowProgram.run c = (c.1,[c.2]) := by
  simp [whiteBigonParallelRowProgram]

/-- Pay all actual cuts, using the supplied original occurrence
numbers in the order of their contacts on the retained host. -/
noncomputable def numericWhiteBigonParallelContactProgram :
    Program (NumericCheckerboardMap × List NumericSweptContact) NumericSweptContactOutput
      (prodBitEncoding numericCheckerboardMapBits (listBitEncoding Contact))
      (prodBitEncoding (listBitEncoding numericSweptIssuedContactBits) numericCheckerboardMapBits) :=
  numericSweptContactProgram.comp
    ((projectFirst numericCheckerboardMapBits (listBitEncoding Contact)).fanout
      ((mapFramedList whiteBigonParallelRowProgram).comp
        (projectSecond numericCheckerboardMapBits (listBitEncoding Contact))))

/-- The program inserts the parallel contacts of a white bigon. -/
@[simp] theorem numericWhiteBigonParallelContactProgram_run (code : NumericCheckerboardMap)
    (contacts : List NumericSweptContact) :
    numericWhiteBigonParallelContactProgram.run (code,contacts) =
      numericSweptContactProgram.run (code,whiteBigonParallelWireRows contacts) := by
  have read : whiteBigonParallelRowProgram.run = fun c => (c.1,[c.2]) :=
    funext whiteBigonParallelRowProgram_run
  simp only [numericWhiteBigonParallelContactProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,mapFramedList_run,read,whiteBigonParallelWireRows]

end SymPlGH.Source
