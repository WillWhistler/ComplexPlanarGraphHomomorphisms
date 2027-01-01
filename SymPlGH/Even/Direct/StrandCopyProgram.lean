module

public import SymPlGH.Even.Direct.StrandOcc
public import SymPlGH.Even.Direct.Cut.CutStartsProgram

/-!
# The orientation of the copy of a letter as a program

Lemmas 14.34 and 14.37 (no word is expanded). The descent to the copy of a letter of a
recipe word stops at the letter node the letter reads (`occStep_leaf`); the copy reads the letter forward exactly when
the letter of the word, read by one descent of the drawing (`drawing_letter_flag`), has the orientation of that node
(`copyOrientProgram`, `copyOrientProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (nsB entProgram entProgram_run inProgram inProgram_run)

/-- **The orientation of a letter of a word of the drawing** is that of the letter of the word program. -/
theorem drawing_letter_flag (p : MacroState) {w : ℕ} (hw : w < p.1.1.length) (j : ℕ) :
    (((((drawingProg p).word w)[j]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1.2 =
      ((p.1.1.word w).getD j (0, false)).2 := by
  have h := word_eraseDecorated (drawingProg p) w
  unfold drawingProg at h ⊢
  rw [eraseDecorated_liftWords, WordProgram.word_append _ _ hw] at h
  rw [List.getD_eq_getElem?_getD, ← h, List.getElem?_map]
  cases ((liftWords (p.1.1 ++ [WordNode.empty])).word w)[j]? <;> rfl

/-- **The orientation of the copy of a letter of a recipe word**, input `(state, (w, j))`: the descent from the copy
of the recipe word `w` to its letter `j` stops at a letter node, and the copy reads the letter forward exactly when the
letter `j` of the word, read by one descent of the drawing, has the orientation of that node. -/
def copyOrientProgram :
    Program (MacroState × (ℕ × ℕ)) Bool (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) BB :=
  let I := prodBitEncoding macroStateBits (prodBitEncoding NB NB)
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let w : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let j : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let ws : Program _ WordProgram I WPB := DerivedProg.wordsP.comp p
  let lens : Program _ (List ℕ) I nsB := CoreProg.wordLensProgram.comp ws
  let tss : Program _ (List ℕ) I nsB := DerivedProg.treeSizesProgram.comp ws
  let root : Program _ ℕ I NB := tableAddrProgram.comp (w.fanout (DerivedProg.derivedRaTableProgram.comp p))
  let base : Program _ ℕ I NB :=
    subtract.comp ((add.comp (root.fanout (constant I NB 1))).fanout ((selectFramedListGetD NB 1).comp (w.fanout tss)))
  let init : Program _ OccSt I occStB := (w.fanout (j.fanout base)).fanout (ws.fanout (lens.fanout tss))
  let leaf : Program _ ℕ I NB :=
    (projectFirst NB _).comp ((projectFirst _ occCtxB).comp (occFoldProgram.comp (init.fanout ws)))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp
    (wordNodeCodeProgram.comp ((selectFramedListGetD wordNodeBits .empty).comp (leaf.fanout ws)))
  let d : Program _ Bool I BB := eqP tag (constant I NB 2)
  let o : Program _ Bool I BB := (projectSecond NB BB).comp ((projectFirst PB _).comp
    ((optionGetD LabB ((0, false), (0, 0))).comp (decoLetterAtProgram.comp ((drawingProgProgram.comp p).fanout
      (w.fanout j)))))
  ifProgram o d (notP d)

/-- **The program computes the orientation of the copy of the letter**, for a letter of a recipe word. -/
theorem copyOrientProgram_run (p : MacroState) {y : ℕ × ℕ} (hy : y.1 ∈ recipeAddrs p)
    (hj : y.2 < (p.1.1.word y.1).length) :
    copyOrientProgram.run (p, y) = ((chainOccs p y.1).getD y.2 (0, false)).2 := by
  have hroot : CompileProg.tableAddr (DerivedProg.derivedRaTableProgram.run p) y.1 = (chainSkeleton p).2 y.1 := by
    rw [← DerivedProg.derivedRa_program (fun _ => emptyDatum) p]
    unfold derivedRa
    rw [derivedChains_snd]
  have hlt : y.1 < p.1.1.length := by
    by_contra hge
    rw [WordProgram.word_of_le _ (by omega)] at hj
    exact absurd hj (Nat.not_lt_zero _)
  have hj' : y.2 < (copyOccs p.1.1 y.1 ((chainSkeleton p).2 y.1 + 1 - treeSize p.1.1 y.1)).length := by
    rw [length_copyOccs]
    exact hj
  obtain ⟨x, d, hx, hd⟩ := occStep_leaf p.1.1 y.1 y.2 _ hj' p.1.1.length hlt
  simp only [copyOrientProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    DerivedProg.wordsP_run, CoreProg.wordLensProgram_run, DerivedProg.treeSizesProgram_run, tableAddrProgram_run, add_run,
    subtract_run, constant_run, selectFramedListGetD_run, hroot, ifProgram_run, eqP, equal_run, notP_run, optionGetD_run,
    decoLetterAtProgram_run, drawingProgProgram_run, wordNodeCodeProgram_run]
  rw [show (treeSizes p.1.1)[y.1]?.getD 1 = treeSize p.1.1 y.1 by rw [← List.getD_eq_getElem?_getD, getD_treeSizes],
    occFoldProgram_run p.1.1 _ hj]
  dsimp only
  rw [List.getD_eq_getElem?_getD] at hx
  rw [hx, chainOccs_eq p hy, List.getD_eq_getElem _ _ hj', hd]
  rw [show liftWords (p.1.1 ++ [WordNode.empty]) = drawingProg p from rfl, drawing_letter_flag p hlt]
  cases d <;> cases ((p.1.1.word y.1).getD y.2 (0, false)).2 <;> rfl

end SymPlGH.Record.Direct.CutGraph
