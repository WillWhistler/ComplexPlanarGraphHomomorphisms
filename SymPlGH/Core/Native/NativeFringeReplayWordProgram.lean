module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Write a fringe replay on the original word table

The right and left occurrence numbers select their currently
bound roots. Each interchange appends the right dual and two
concatenations and replaces only the left occurrence's root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NativeFringeReplayWordProgram.N := natBitEncoding
open NativeFringeReplayWordProgram
abbrev NativeFringeReplayWordProgram.B := boolBitEncoding
abbrev NativeFringeReplayWordProgram.Ref := prodBitEncoding N N
abbrev NativeFringeReplayWordProgram.Roots := listBitEncoding N
abbrev NativeFringeReplayWordProgram.Label := optionBitEncoding (prodBitEncoding N B)

/-- A word table: an addressed word and a list of roots. -/
abbrev FringeWordTable := AddressedWord × List ℕ
/-- The bit encoding of word tables. -/
abbrev fringeWordTableBits : BitEncoding FringeWordTable := prodBitEncoding addressedWordBits Roots

abbrev NativeFringeReplayWordProgram.Input := prodBitEncoding fringeWordTableBits Ref

def dualRowProgram : Program ℕ AddressedWordRow N addressedWordRowBits :=
  (constant N Label none).fanout
    ((constant N B true).fanout ((constant N B true).fanout ((Program.identity N).fanout (constant N N 0))))

def catRowProgram : Program (ℕ × ℕ) AddressedWordRow Ref addressedWordRowBits :=
  (constant Ref Label none).fanout
    ((constant Ref B true).fanout ((constant Ref B false).fanout (Program.identity Ref)))

/-- Use only the current addressed word table and the original
numerals of the next adjacent pair. -/
def fringeWordReplayStep : Program (FringeWordTable × (ℕ × ℕ)) FringeWordTable Input fringeWordTableBits := by
  let state := projectFirst fringeWordTableBits Ref
  let words := (projectFirst addressedWordBits Roots).comp state
  let roots := (projectSecond addressedWordBits Roots).comp state
  let site := projectSecond fringeWordTableBits Ref
  let left := (projectFirst N N).comp site
  let right := (projectSecond N N).comp site
  let root (which : Program (FringeWordTable × (ℕ × ℕ)) ℕ Input N) :=
    (selectFramedListGetD N 0).comp (which.fanout roots)
  let fresh := (lengthFramedList addressedWordRowBits).comp words
  let successor (k : ℕ) := add.comp (fresh.fanout (constant Input N k))
  let dual := dualRowProgram.comp (root right)
  let joined := catRowProgram.comp ((root left).fanout (root right))
  let replayed := catRowProgram.comp (fresh.fanout (successor 1))
  let one := singletonFramedList addressedWordRowBits
  let append := appendFramedList addressedWordRowBits
  let first := append.comp (words.fanout (one.comp dual))
  let second := append.comp (first.fanout (one.comp joined))
  let third := append.comp (second.fanout (one.comp replayed))
  let update := (setFramedList N).comp ((left.fanout (successor 2)).fanout roots)
  exact third.fanout update

/-- The program writes precisely the three instructions for
`Dual(W) ⊗ (Z ⊗ W)` and rebinds the same left numeral. -/
theorem fringeWordReplayStep_run (words : AddressedWord) (roots : List ℕ) (left right : ℕ) :
    let k := words.length
    let oldLeft := roots[left]?.getD 0
    let oldRight := roots[right]?.getD 0
    fringeWordReplayStep.run ((words,roots),left,right) =
      (words ++ [(WordNode.dual oldRight : WordNode ℕ ℕ).addressedRow,
        (WordNode.cat oldLeft oldRight : WordNode ℕ ℕ).addressedRow,
        (WordNode.cat k (k+1) : WordNode ℕ ℕ).addressedRow],roots.set left (k+2)) := by
  simp only [fringeWordReplayStep,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,
    selectFramedListGetD_run,lengthFramedList_run,constant_run,add_run,
    singletonFramedList_run,appendFramedList_run,setFramedList_run,dualRowProgram,catRowProgram,
    WordNode.addressedRow,List.append_assoc,List.singleton_append]
  rfl

namespace WordDag

variable {n : ℕ} (d : WordDag ℕ n) (left right : Fin n)

/-- The three bounded constructors at one exact interchange. -/
def afterFringeInterchange : WordDag ℕ (n+3) :=
  let dual := d.push (.dual right)
  let append := dual.push (.cat left.castSucc right.castSucc)
  append.push (.cat (Fin.last n).castSucc (Fin.last (n+1)))

/-- The paid writer emits the same typed word constructors
using the two old addresses printed in the current state. -/
theorem fringeWordReplayStep_exact (roots : List ℕ) (leftRef rightRef : ℕ)
    (lread : roots[leftRef]? = some left.val) (rread : roots[rightRef]? = some right.val) :
    fringeWordReplayStep.run ((d.addressedWord,roots),leftRef,rightRef) =
      ((d.afterFringeInterchange left right).addressedWord,roots.set leftRef (n+2)) := by
  simp only [fringeWordReplayStep_run,addressedWord_length,lread,rread,Option.getD_some,
    afterFringeInterchange,addressedWord_push,WordNode.map,Fin.val_castSucc,Fin.val_last,
    List.append_assoc,List.singleton_append]
  rfl

end WordDag

end SymPlGH.NativeOwner
