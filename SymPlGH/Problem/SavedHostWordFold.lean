module

public import SymPlGH.Problem.SavedHostAddressedWord
public import SymPlGH.Problem.ArchivedHostLeafPaths
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Replay the saved host word constructors

The postorder interpreter keeps the old word table and a stack
of numeric roots. It reads the original strip register at each
unary node and uses the same addressed interchange as a decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_savedHostWordFold := natBitEncoding
abbrev B_savedHostWordFold := boolBitEncoding
abbrev F_savedHostWordFold := archivedHostFringeBits
abbrev Roots_savedHostWordFold := listBitEncoding N_savedHostWordFold
abbrev W_savedHostWordFold := addressedWordBits
abbrev SavedHostWordFold.Hints := listBitEncoding unitBitEncoding
open SavedHostWordFold
abbrev SavedHostWordFold.Tag := optionBitEncoding F_savedHostWordFold
abbrev SavedHostWordFold.Leaf := prodBitEncoding Tag Hints
abbrev SavedHostWordFold.Unary := prodBitEncoding N_savedHostWordFold Hints
abbrev SavedHostWordFold.Binary := prodBitEncoding unitBitEncoding Hints

/-- The fixed inputs are the original empty address and strip-word
register. Both retain their original numeric names. -/
abbrev SavedHostWordRoster := ℕ × List ℕ
/-- The bit encoding of `SavedHostWordRoster`, as pairs of `N` and `Roots`. -/
abbrev savedHostWordRosterBits : BitEncoding SavedHostWordRoster := prodBitEncoding N_savedHostWordFold Roots_savedHostWordFold

/-- The mutable part is the addressed table and the postorder stack. -/
abbrev SavedHostWordState := FringeWordTable × SavedHostWordRoster
/-- The bit encoding of `SavedHostWordState`, as pairs of `fringeWordTableBits` and
    `savedHostWordRosterBits`. -/
abbrev savedHostWordStateBits : BitEncoding SavedHostWordState :=
    prodBitEncoding fringeWordTableBits savedHostWordRosterBits
abbrev T_savedHostWordFold := layeredHostInstructionBits F_savedHostWordFold
abbrev Input_savedHostWordFold := prodBitEncoding savedHostWordStateBits T_savedHostWordFold

def SavedHostWordFold.leafTag := twoWaySumProgram (projectFirst Tag Hints)
  (constant (sumBitEncoding Unary Binary) Tag none)

def unaryAddress := twoWaySumProgram (constant Leaf N_savedHostWordFold 0)
  (twoWaySumProgram (projectFirst N_savedHostWordFold Hints) (constant Binary N_savedHostWordFold 0))

def SavedHostWordFold.isLeaf := twoWaySumProgram (constant Leaf B_savedHostWordFold true) (constant (sumBitEncoding Unary Binary) B_savedHostWordFold false)

def isUnary := twoWaySumProgram (constant Leaf B_savedHostWordFold false)
  (twoWaySumProgram (constant Unary B_savedHostWordFold true) (constant Binary B_savedHostWordFold false))

def wordHandleProgram := (projectSecond B_savedHostWordFold N_savedHostWordFold).comp (projectSecond N_savedHostWordFold (prodBitEncoding B_savedHostWordFold N_savedHostWordFold))

/-- A leaf pushes the original root, a host strip applies the fixed
three-instruction interchange, and a product joins its two roots. -/
def savedHostWordStep : Program (SavedHostWordState × ArchivedHostToken) SavedHostWordState Input_savedHostWordFold
    savedHostWordStateBits := by
  let state := projectFirst savedHostWordStateBits T_savedHostWordFold
  let token := projectSecond savedHostWordStateBits T_savedHostWordFold
  let pair := (projectFirst fringeWordTableBits savedHostWordRosterBits).comp state
  let roster := (projectSecond fringeWordTableBits savedHostWordRosterBits).comp state
  let words := (projectFirst W_savedHostWordFold Roots_savedHostWordFold).comp pair
  let stack := (projectSecond W_savedHostWordFold Roots_savedHostWordFold).comp pair
  let empty := (projectFirst N_savedHostWordFold Roots_savedHostWordFold).comp roster
  let strips := (projectSecond N_savedHostWordFold Roots_savedHostWordFold).comp roster
  let zero := constant Input_savedHostWordFold N_savedHostWordFold 0
  let one := constant Input_savedHostWordFold N_savedHostWordFold 1
  let head := (selectFramedListGetD N_savedHostWordFold 0).comp (zero.fanout stack)
  let second := (selectFramedListGetD N_savedHostWordFold 0).comp (one.fanout stack)
  let tag := leafTag.comp token
  let fringe := wordHandleProgram.comp ((optionGetD F_savedHostWordFold (0,false,0)).comp tag)
  let leaf := (selectByBool N_savedHostWordFold).comp (((optionIsSome F_savedHostWordFold).comp tag).fanout (fringe.fanout empty))
  let cons := consFramedList N_savedHostWordFold
  let leafWrite := words.fanout (cons.comp (leaf.fanout stack))
  let strip := (selectFramedListGetD N_savedHostWordFold 0).comp ((unaryAddress.comp token).fanout strips)
  let pack := cons.comp (head.fanout ((singletonFramedList N_savedHostWordFold).comp strip))
  let bend := fringeWordReplayStep.comp ((words.fanout pack).fanout (zero.fanout one))
  let bendTable := (projectFirst W_savedHostWordFold Roots_savedHostWordFold).comp bend
  let bendRoot := ((selectFramedListGetD N_savedHostWordFold 0).comp
    ((constant fringeWordTableBits N_savedHostWordFold 0).fanout (projectSecond W_savedHostWordFold Roots_savedHostWordFold))).comp bend
  let bendWrite := bendTable.fanout (cons.comp (bendRoot.fanout ((dropPrefixFramedList N_savedHostWordFold 1).comp stack)))
  let join := groupedWordConsProgram.comp ((words.fanout head).fanout second)
  let joinTable := (projectFirst W_savedHostWordFold N_savedHostWordFold).comp join
  let joinRoot := (projectSecond W_savedHostWordFold N_savedHostWordFold).comp join
  let joinWrite := joinTable.fanout (cons.comp (joinRoot.fanout ((dropPrefixFramedList N_savedHostWordFold 2).comp stack)))
  let length := (lengthFramedList N_savedHostWordFold).comp stack
  let bendFits := lessThan.comp (zero.fanout length)
  let joinFits := lessThan.comp (one.fanout length)
  let bendChecked := (selectByBool fringeWordTableBits).comp (bendFits.fanout (bendWrite.fanout pair))
  let joinChecked := (selectByBool fringeWordTableBits).comp (joinFits.fanout (joinWrite.fanout pair))
  let internal := (selectByBool fringeWordTableBits).comp ((isUnary.comp token).fanout (bendChecked.fanout joinChecked))
  let written := (selectByBool fringeWordTableBits).comp ((isLeaf.comp token).fanout (leafWrite.fanout internal))
  exact written.fanout roster

/-- A leaf token pushes onto the stack the fringe address of its tag, or the roster's empty address
    when there is no tag. -/
theorem savedHostWordStep_leaf (words : AddressedWord) (stack : List ℕ) (roster : SavedHostWordRoster)
    (tag : Option ArchivedHostFringe) (hints : List Unit) :
    savedHostWordStep.run (((words,stack),roster),.inl (tag,hints)) =
      ((words,tag.elim roster.1 (fun f => f.2.2) :: stack),roster) := by
  cases tag <;> rfl

/-- A strip token over the top of the stack appends the dual of the strip, the concatenation of the
    top with the strip, and the concatenation of these two new nodes, and replaces the top by the
    last. -/
theorem savedHostWordStep_strip (words : AddressedWord) (root : ℕ) (stack : List ℕ) (roster : SavedHostWordRoster)
    (address : ℕ) (hints : List Unit) :
    let strip := roster.2[address]?.getD 0
    let fresh := words.length
    savedHostWordStep.run (((words,root :: stack),roster),.inr (.inl (address,hints))) =
      ((words ++ [(WordNode.dual strip : WordNode ℕ ℕ).addressedRow,
        (WordNode.cat root strip : WordNode ℕ ℕ).addressedRow,
        (WordNode.cat fresh (fresh+1) : WordNode ℕ ℕ).addressedRow],(fresh+2) :: stack),roster) := by
  simp only [savedHostWordStep,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    constant_run,selectFramedListGetD_run,consFramedList_run,singletonFramedList_run,
    dropPrefixFramedList_run,lengthFramedList_run,lessThan_run,selectByBool_run,
    isLeaf,isUnary,unaryAddress,
    fringeWordReplayStep_run,List.length_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,List.drop_succ_cons,List.drop_zero]
  rfl

/-- A product token pops `right` and `left`, appends their concatenation node to the words, and
    pushes its address. -/
theorem savedHostWordStep_product (words : AddressedWord) (left right : ℕ) (stack : List ℕ)
    (roster : SavedHostWordRoster) (hints : List Unit) :
    savedHostWordStep.run (((words,right :: left :: stack),roster),.inr (.inr ((),hints))) =
      ((words ++ [(WordNode.cat left right : WordNode ℕ ℕ).addressedRow],words.length :: stack),roster) := by
  simp only [savedHostWordStep,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    constant_run,selectFramedListGetD_run,consFramedList_run,dropPrefixFramedList_run,
    lengthFramedList_run,lessThan_run,selectByBool_run,isLeaf,isUnary,
    groupedWordConsProgram_run,List.length_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,List.drop_succ_cons,List.drop_zero]
  rfl

/-- A strip token on an empty stack does nothing. -/
theorem savedHostWordStep_emptyStrip (words : AddressedWord) (roster : SavedHostWordRoster)
    (address : ℕ) (hints : List Unit) :
    savedHostWordStep.run (((words,[]),roster),.inr (.inl (address,hints))) = ((words,[]),roster) := by
  rfl

/-- A product token with fewer than two stack entries does nothing. -/
theorem savedHostWordStep_shortProduct (words : AddressedWord) (stack : List ℕ) (roster : SavedHostWordRoster)
    (hints : List Unit) (short : stack.length ≤ 1) :
    savedHostWordStep.run (((words,stack),roster),.inr (.inr ((),hints))) = ((words,stack),roster) := by
  cases stack with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest => simp at short

end SymPlGH.Record
