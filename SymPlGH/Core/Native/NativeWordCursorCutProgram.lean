module

public import SymPlGH.Core.Native.NativeWordCursorScanProgram
public import SymPlGH.Core.Native.NativeWordCursorProgram

/-!
# Scan and write a persistent word cut

The input contains the next free and empty-word addresses, the end
chosen at the cursor tip, the addressed table and the descent path.
The output contains the two cut addresses and the added instructions.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- The input of the cut writer: control data and a scan state with a path. -/
abbrev CutInput := (ℕ × (ℕ × Bool)) × (ScanState × List Bool)

abbrev NativeWordCursorCutProgram.N := natBitEncoding
open NativeWordCursorCutProgram
abbrev NativeWordCursorCutProgram.B := boolBitEncoding
abbrev controlBits := prodBitEncoding N (prodBitEncoding N B)
abbrev readBits := inputEncoding scanBits B

/-- The bit encoding of cut inputs. -/
def cutInputBits : BitEncoding CutInput := prodBitEncoding controlBits readBits

/-- Follow the actual recorded addresses and write the cursor's
fresh instructions, leaving the original roster available to both
output handles. -/
noncomputable def cutProgram : Program CutInput Replay cutInputBits replayBits := by
  let control := projectFirst controlBits readBits
  let next := (projectFirst N (prodBitEncoding N B)).comp control
  let cut := (projectSecond N (prodBitEncoding N B)).comp control
  let empty := (projectFirst N B).comp cut
  let after := (projectSecond N B).comp cut
  let scanned := scanProgram.comp (projectSecond controlBits readBits)
  let savedBits := listBitEncoding frameBits
  let data := (projectSecond (listBitEncoding cursorRowBits) (prodBitEncoding N savedBits)).comp scanned
  let leaf := (projectFirst N savedBits).comp data
  let tape := (projectSecond N savedBits).comp data
  let tipPair := (selectByBool (prodBitEncoding N N)).comp
    (after.fanout ((leaf.fanout empty).fanout (empty.fanout leaf)))
  let cleared := constant cutInputBits (listBitEncoding newNodeBits) []
  let initial := next.fanout (tipPair.fanout cleared)
  exact replayProgram.comp (initial.fanout tape)

end SymPlGH.NativeOwner.WordCursor
