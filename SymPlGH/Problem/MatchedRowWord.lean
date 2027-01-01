module

public import SymPlGH.Problem.Record.RecordMatchedRows
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# An ordered word as a matched-row record

Each letter is a selected physical stencil. The terminal
empty word contributes the identity. Ordered binary nodes
compose the column-preserving row messages in word order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Letter : Type}

/-- Matched-row record entries. -/
abbrev MatchedRowWordEntry (Letter : Type) := FixedRecordEntryInstruction Unit (Option Letter) Unit Unit

section Semantics

variable {K Label D : Type} [Field K] [Fintype D] [DecidableEq D] {width : ℕ}
variable (chart : (Label → Matrix D D K) ≃ₗ[K] (Fin width → K))
  (letter : Letter → Label → Matrix D D K)

end Semantics

abbrev wordLeaf (x : Option Letter) : MatchedRowWordEntry Letter := .inl (x, ())
abbrev wordJoin : MatchedRowWordEntry Letter := .inr (.inr ((), ()))

/-- The runtime input has one frame per selected stencil,
one identity frame and one join frame per selected stencil. -/
def matchedRowWordEntryPostorder (word : List Letter) : List (MatchedRowWordEntry Letter) :=
  (word.map fun x => wordLeaf (some x)) ++ [wordLeaf none] ++ word.map (fun _ => wordJoin)

/-- The bit encoding of `MatchedRowWordEntry Letter`. -/
abbrev matchedRowWordEntryBits (letterBits : BitEncoding Letter) : BitEncoding (MatchedRowWordEntry Letter) :=
  fixedRecordEntryInstructionBits unitBitEncoding (optionBitEncoding letterBits) unitBitEncoding unitBitEncoding

/-- Print the two ordered frame banks from the original
letter list. The join frames are counted by actual letters. -/
def matchedRowWordPrinter (letterBits : BitEncoding Letter) :
    Program (List Letter) (List (MatchedRowWordEntry Letter))
      (listBitEncoding letterBits) (listBitEncoding (matchedRowWordEntryBits letterBits)) := by
  let O := optionBitEncoding letterBits
  let L := prodBitEncoding O unitBitEncoding
  let U := prodBitEncoding unitBitEncoding unitBitEncoding
  let E := matchedRowWordEntryBits letterBits
  let leaves := mapFramedList ((sumInl L (sumBitEncoding U U)).comp
    ((optionSome letterBits).fanout (constant letterBits unitBitEncoding ())))
  let joins := mapFramedList (constant letterBits E (wordJoin : MatchedRowWordEntry Letter))
  let empty := constant (listBitEncoding letterBits) (listBitEncoding E) [wordLeaf none]
  exact (appendFramedList E).comp (((appendFramedList E).comp (leaves.fanout empty)).fanout joins)

/-- The word printer prints the entry postorder. -/
@[simp] theorem matchedRowWordPrinter_run (letterBits : BitEncoding Letter) (word : List Letter) :
    (matchedRowWordPrinter letterBits).run word = matchedRowWordEntryPostorder word := by
  simp only [matchedRowWordPrinter, Program.comp_run, Program.fanout_run, appendFramedList_run,
    mapFramedList_run, matchedRowWordEntryPostorder]
  rfl

variable {Label D : Type} [Fintype D] [DecidableEq D] [Fintype Letter] {width : ℕ}
variable (F : ExactFieldPresentation) (letterBits : BitEncoding Letter)
  (chart : (Label → Matrix D D F.K) ≃ₗ[F.K] (Fin width → F.K))
  (letter : Letter → Label → Matrix D D F.K)
  (root : (Fin width → F.K) →ₗ[F.K] F.K)

end SymPlGH.Record
