module

public import SymPlGH.Problem.White.WhiteBigonWordDirectory
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Carry both directions of each old word through its paid contact

The first emitted arm returns toward the selected old end. The second
continues toward its original mate. Both original word handles remain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_whiteBigonSuccessorWordDirectory := natBitEncoding
abbrev Map_whiteBigonSuccessorWordDirectory := numericCheckerboardMapBits
abbrev WhiteBigonSuccessorWordDirectory.Names := listBitEncoding N_whiteBigonSuccessorWordDirectory
open WhiteBigonSuccessorWordDirectory
abbrev WhiteBigonSuccessorWordDirectory.Source := prodBitEncoding Map_whiteBigonSuccessorWordDirectory Names
abbrev Contact_whiteBigonSuccessorWordDirectory := numericSweptContactBits
abbrev WhiteBigonSuccessorWordDirectory.Contacts := listBitEncoding Contact_whiteBigonSuccessorWordDirectory
abbrev Input_whiteBigonSuccessorWordDirectory := prodBitEncoding Map_whiteBigonSuccessorWordDirectory (prodBitEncoding Contacts Names)

def contactWordPairProgram : Program
    ((NumericCheckerboardMap × List ℕ) × NumericSweptContact) (List ℕ) (prodBitEncoding Source Contact_whiteBigonSuccessorWordDirectory) Names := by
  let live := projectFirst Source Contact_whiteBigonSuccessorWordDirectory
  let before := (projectFirst Map_whiteBigonSuccessorWordDirectory Names).comp live
  let words := (projectSecond Map_whiteBigonSuccessorWordDirectory Names).comp live
  let pairing := (projectSecond Names Names).comp before
  let request := (projectFirst N_whiteBigonSuccessorWordDirectory (prodBitEncoding N_whiteBigonSuccessorWordDirectory N_whiteBigonSuccessorWordDirectory)).comp (projectSecond Source Contact_whiteBigonSuccessorWordDirectory)
  let read := selectFramedListGetD N_whiteBigonSuccessorWordDirectory 0
  let opposite := read.comp (request.fanout pairing)
  exact listFixedPrograms (prodBitEncoding Source Contact_whiteBigonSuccessorWordDirectory) N_whiteBigonSuccessorWordDirectory [read.comp (opposite.fanout words),read.comp (request.fanout words)]

/-- Append the two original directed word names at each paid pair of
successor arms, in the order of the same contact list. -/
def whiteBigonSuccessorWordDirectoryProgram :
    Program (NumericCheckerboardMap × List NumericSweptContact × List ℕ) (List ℕ) Input_whiteBigonSuccessorWordDirectory Names := by
  let before := projectFirst Map_whiteBigonSuccessorWordDirectory (prodBitEncoding Contacts Names)
  let payload := projectSecond Map_whiteBigonSuccessorWordDirectory (prodBitEncoding Contacts Names)
  let contacts := (projectFirst Contacts Names).comp payload
  let words := (projectSecond Contacts Names).comp payload
  let pairs := (retainedWordRow contactWordPairProgram).comp ((before.fanout words).fanout contacts)
  exact (flattenFramedListFrom N_whiteBigonSuccessorWordDirectory).comp (words.fanout pairs)

end SymPlGH.Record
