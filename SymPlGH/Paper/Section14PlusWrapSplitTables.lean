module

public import SymPlGH.Paper.Section14PlusWrapSplit

/-! The flattening addresses and lengths used in simultaneous subdivision. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run idxsProgram idxsProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- Both lookup tables are indexed by the original program. -/
def cutDB (ws : WordProgram) : CutDB :=
  (ws, (List.range ws.length).map (Cat.flatAddr ws),
    (List.range ws.length).map fun i => (oflat Cat ws i false).length)

theorem cutDB_addr (ws : WordProgram) (i : ℕ) (hi : i < ws.length) :
    (cutDB Cat ws).2.1.getD i 0 = Cat.flatAddr ws i := by
  unfold cutDB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

/-- Out-of-range nodes denote the empty word. Reversing the orientation
does not affect its length. -/
theorem cutDB_width (ws : WordProgram) (i : ℕ) (b : Bool) :
    (cutDB Cat ws).2.2.getD i 0 = (oflat Cat ws i b).length := by
  unfold cutDB
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < ws.length
  · rw [List.getElem?_eq_getElem (by simp [hi])]
    cases b <;> simp [oflat, NativeOwner.WordNode.dualWord]
  · rw [List.getElem?_eq_none (by simp [Nat.le_of_not_gt hi])]
    have hw : ws.word i = [] := by
      unfold WordProgram.word WordProgram.reads
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        rw [WordProgram.length_readsFrom]
        simpa using Nat.le_of_not_gt hi)]
      rfl
    cases b <;> simp [oflat, hw, PlusCatalogue.flatW, NativeOwner.WordNode.dualWord]

/-- Read widths from the supplied lengths of the plus program, without
expanding any word. -/
def cutDBP (CP : Cat.Programs) :
    Program (WordProgram × List ℕ) CutDB (prodBitEncoding programBits LNB) cutDBB :=
  let src := projectFirst programBits LNB
  let addr := mapWithProgram ((idxsProgram wordNodeBits).comp src)
    (CP.flatAddr.comp ((inProgram src).fanout (entProgram NB)))
  src.fanout (addr.fanout (mapWithProgram addr
    (getDP (entProgram NB) (inProgram (projectSecond programBits LNB)) 0)))

theorem cutDBP_run (CP : Cat.Programs) (ws : WordProgram) :
    (cutDBP Cat CP).run (ws, wordLens (Cat.plusProgram ws)) = cutDB Cat ws := by
  simp only [cutDBP, cutDB, Program.fanout_run, mapWithProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, idxsProgram_run, getDP_run, inProgram_run, entProgram_run, CP.flatAddr_run, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply, ← word_length, Cat.word_flatAddr ws i (List.mem_range.mp hi)]
  rfl


end SymPlGH.Paper.Section14Composite
