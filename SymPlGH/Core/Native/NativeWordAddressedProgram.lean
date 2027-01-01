module

public import SymPlGH.Core.Native.NativeWordCursorCutProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# Persistent cuts of the word table with its named letters

The same table holds each letter's semantic name and the operator
rows used to follow cursors. A cut appends only concatenations and
duals. Each old leaf keeps its name and original address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NativeWordAddressedProgram.N := natBitEncoding
open NativeWordAddressedProgram
abbrev NativeWordAddressedProgram.B := boolBitEncoding
abbrev NativeWordAddressedProgram.Pair := prodBitEncoding N N
abbrev LetterBits := optionBitEncoding (prodBitEncoding N B)

/-- A row of an addressed word: an optional named letter with orientation, and a cursor row. -/
abbrev AddressedWordRow := Option (ℕ × Bool) × WordCursor.CursorRow
/-- The bit encoding of addressed word rows. -/
abbrev addressedWordRowBits : BitEncoding AddressedWordRow := prodBitEncoding LetterBits WordCursor.cursorRowBits
/-- An addressed word: a list of rows. -/
abbrev AddressedWord := List AddressedWordRow
/-- The bit encoding of addressed words. -/
abbrev addressedWordBits : BitEncoding AddressedWord := listBitEncoding addressedWordRowBits

/-- The operator table of the original cut and the semantic
binding of a letter share one persistent address. -/
def WordNode.addressedRow : WordNode ℕ ℕ → AddressedWordRow
  | .empty => (none,false,false,0,0)
  | .letter a sign => (some (a,sign),false,false,0,0)
  | .cat i j => (none,true,false,i,j)
  | .dual i => (none,true,true,i,0)

/-- The addressed word of a word program. -/
def WordDag.addressedWord {n : ℕ} (d : WordDag ℕ n) : AddressedWord := d.code.map WordNode.addressedRow

/-- The addressed word of a word table has one entry per node. -/
@[simp] theorem WordDag.addressedWord_length {n : ℕ} (d : WordDag ℕ n) :
    d.addressedWord.length = n := by
  simp [WordDag.addressedWord]

/-- Pushing a node appends its addressed form to the addressed word. -/
@[simp] theorem WordDag.addressedWord_push {n : ℕ} (d : WordDag ℕ n) (instruction : WordNode ℕ (Fin n)) :
    (d.push instruction).addressedWord = d.addressedWord ++ [(instruction.map Fin.val).addressedRow] := by
  simp [WordDag.addressedWord]

def addressedWordFreshRow : Program WordCursor.NewNode AddressedWordRow
    WordCursor.newNodeBits addressedWordRowBits := by
  let left : Program (ℕ × ℕ) AddressedWordRow Pair addressedWordRowBits :=
    (constant Pair LetterBits none).fanout
      ((constant Pair B true).fanout ((constant Pair B false).fanout (Program.identity Pair)))
  let right : Program ℕ AddressedWordRow N addressedWordRowBits :=
    (constant N LetterBits none).fanout
      ((constant N B true).fanout ((constant N B true).fanout ((Program.identity N).fanout (constant N N 0))))
  exact twoWaySumProgram left right

/-- A cut of an addressed word: a position, a node with a side flag, and a path. -/
abbrev AddressedWordCut := (ℕ × (ℕ × Bool)) × List Bool
/-- The bit encoding of cuts. -/
abbrev addressedWordCutBits : BitEncoding AddressedWordCut :=
  prodBitEncoding (prodBitEncoding N (prodBitEncoding N B)) (listBitEncoding B)

/-- Split the word at the indicated path, followed from the stored
root. The new words are addressed in the extended table. -/
def addressedWordCutProgram : Program (AddressedWord × AddressedWordCut) (AddressedWord × (ℕ × ℕ))
    (prodBitEncoding addressedWordBits addressedWordCutBits) (prodBitEncoding addressedWordBits Pair) := by
  let Control := prodBitEncoding N (prodBitEncoding N B)
  let S := listBitEncoding B
  let F := listBitEncoding WordCursor.frameBits
  let Fresh := listBitEncoding WordCursor.newNodeBits
  let table := projectFirst addressedWordBits addressedWordCutBits
  let instruction := projectSecond addressedWordBits addressedWordCutBits
  let control := (projectFirst Control S).comp instruction
  let root := (projectFirst N (prodBitEncoding N B)).comp control
  let cursor := (projectSecond N (prodBitEncoding N B)).comp control
  let next := (lengthFramedList addressedWordRowBits).comp table
  let instructions := (mapFramedList (projectSecond LetterBits WordCursor.cursorRowBits)).comp table
  let tape := constant (prodBitEncoding addressedWordBits addressedWordCutBits) F []
  let reader := (instructions.fanout (root.fanout tape)).fanout ((projectSecond Control S).comp instruction)
  let written := WordCursor.cutProgram.comp ((next.fanout cursor).fanout reader)
  let output := (projectSecond N (prodBitEncoding Pair Fresh)).comp written
  let cuts := (projectFirst Pair Fresh).comp output
  let added := (mapFramedList addressedWordFreshRow).comp ((projectSecond Pair Fresh).comp output)
  exact ((appendFramedList addressedWordRowBits).comp (table.fanout added)).fanout cuts

/-- The bit fields of each operator row fit the size of its actual
word table. Letter-name sizes are paid for by the original rows. -/
theorem WordDag.addressedWord_rowSize_le {n : ℕ} (d : WordDag ℕ n) {row : AddressedWordRow}
    (member : row ∈ d.addressedWord) :
    addressedWordRowBits.size row ≤ 2 * LetterBits.size row.1 + 3*n + 10 := by
  unfold WordDag.addressedWord at member
  obtain ⟨node,inCode,rfl⟩ := List.mem_map.mp member
  obtain ⟨i,read⟩ := List.mem_iff_get.mp inCode
  have actual := d.code_at (i.cast d.code_length)
  rw [show (i.cast d.code_length).val = i.val from rfl,List.getElem?_eq_getElem i.isLt] at actual
  have indexed : d.code.get i = (d.node (i.cast d.code_length)).map Fin.val := Option.some.inj actual
  rw [← read,indexed]
  generalize d.node (i.cast d.code_length) = node
  have zero : N.size 0 = 0 := rfl
  cases node with
  | empty =>
    change 2*LetterBits.size none+1+(3+(3+(2*N.size 0+1+N.size 0))) ≤ 2*LetterBits.size none+3*n+10
    omega
  | letter a sign =>
    simp only [WordNode.map,WordNode.addressedRow,addressedWordRowBits,WordCursor.cursorRowBits,prodBitEncoding_size]
    change 2*LetterBits.size (some (a,sign))+1+(3+(3+(2*N.size 0+1+N.size 0))) ≤
      2*LetterBits.size (some (a,sign))+3*n+10
    omega
  | cat k j =>
    have hK : N.size k.val ≤ n := by rw [natBitEncoding_size_eq_natSize]; exact (natSize_le_self _).trans k.isLt.le
    have hJ : N.size j.val ≤ n := by rw [natBitEncoding_size_eq_natSize]; exact (natSize_le_self _).trans j.isLt.le
    simp only [WordNode.map,WordNode.addressedRow,addressedWordRowBits,WordCursor.cursorRowBits,prodBitEncoding_size]
    change 2 * LetterBits.size none + 1 + (2 * 1 + 1 + (2 * 1 + 1 + (2 * N.size k.val + 1 + N.size j.val))) ≤ _
    omega
  | dual k =>
    have hK : N.size k.val ≤ n := by rw [natBitEncoding_size_eq_natSize]; exact (natSize_le_self _).trans k.isLt.le
    simp only [WordNode.map,WordNode.addressedRow,addressedWordRowBits,WordCursor.cursorRowBits,prodBitEncoding_size]
    change 2 * LetterBits.size none + 1 + (2 * 1 + 1 + (2 * 1 + 1 + (2 * N.size k.val + 1 + N.size 0))) ≤ _
    omega

end SymPlGH.NativeOwner
