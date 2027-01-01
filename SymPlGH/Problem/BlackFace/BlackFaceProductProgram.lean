module

public import SymPlGH.Problem.BlackFace.BlackFaceProductTree
public import SymPlGH.Problem.Selected.SelectedFaceRecord
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Printing the ordered product tree of a selected face

The selected face tour keeps the original labelled occurrences.
Its list prints the leaves, the product coupons for the tail, and
one trace coupon. The empty input prints the empty list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

variable {Letter : Type}

/-- An instruction of the product tree. -/
abbrev BlackFaceProductInstruction (Letter : Type) := FixedRecordInstruction Unit Letter Unit Unit

/-- The bit encoding of `BlackFaceProductInstruction Letter`. -/
abbrev blackFaceProductInstructionBits (letterBits : BitEncoding Letter) :
    BitEncoding (BlackFaceProductInstruction Letter) :=
  fixedRecordInstructionBits unitBitEncoding letterBits unitBitEncoding unitBitEncoding

/-- The standard framed-list compiler for the ordered product tree. -/
def blackFaceProductPrinter (letterBits : BitEncoding Letter) :
    Program (List Letter) (List (BlackFaceProductInstruction Letter))
      (listBitEncoding letterBits) (listBitEncoding (blackFaceProductInstructionBits letterBits)) := by
  let B := listBitEncoding letterBits
  let E := blackFaceProductInstructionBits letterBits
  let L := prodBitEncoding letterBits (listBitEncoding unitBitEncoding)
  let U := prodBitEncoding unitBitEncoding (listBitEncoding unitBitEncoding)
  let leaf : Program Letter (BlackFaceProductInstruction Letter) letterBits E := (sumInl L (sumBitEncoding U U)).comp
    ((Program.identity letterBits).fanout (constant letterBits (listBitEncoding unitBitEncoding) [()]))
  let leaves := (mapFramedList leaf)
  let joins := (mapFramedList (constant letterBits E (.inr (.inr ((),[()]))))).comp (dropFirstFramedList letterBits)
  let head := (takeFramedList letterBits).comp ((constant B natBitEncoding 1).fanout (Program.identity B))
  let traces := (mapFramedList (constant letterBits E (.inr (.inl ((),[()]))))).comp head
  exact (appendFramedList E).comp (((appendFramedList E).comp (leaves.fanout joins)).fanout traces)

set_option backward.isDefEq.respectTransparency false in
/-- The black face product printer prints the black face product postorder of the word. -/
@[simp] theorem blackFaceProductPrinter_run (letterBits : BitEncoding Letter) (word : List Letter) :
    (blackFaceProductPrinter letterBits).run word = blackFaceProductPostorder word := by
  simp only [blackFaceProductPrinter,Program.comp_run,Program.fanout_run,appendFramedList_run,mapFramedList_run,
    dropFirstFramedList_run,takeFramedList_run,blackFaceProductPostorder,List.drop_one]
  rfl

end SymPlGH.Record
