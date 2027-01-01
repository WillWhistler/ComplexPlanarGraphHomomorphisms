module

public import SymPlGH.Paper.Section14RecordPlusDecoRunLegLeaf

/-!
# The numbers of letters of the datum of the nodes of a program, as a program (Section 14.10)

When the letters of the kit are spelled by `wl` (`Cat.wl = flatLetter wl`), the number of letters of the datum of the
string of a node of a program (`PlusCatalogue.flatLen`) is the length of the word at its address in the program of
the strings (`flatD`, `word_flatD`); these lengths are read off the program of the strings (`flatLensP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run wordLens
  wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word)
  {I : Type} {eI : BitEncoding I} (wsP : Program I WordProgram eI programBits)
  (flP : Program Letter Word PB (listBitEncoding PB))

/-- The labels `(0, 0)`. -/
abbrev zeroLabP : Program ((ℕ × ℕ) × I) (ℕ × ℕ) (prodBitEncoding LabB eI) LabB := constant _ LabB (0, 0)

/-- **The numbers of letters of the datum of the nodes of a program, as a program.** -/
def flatLensP : Program I (List ℕ) eI (listBitEncoding NB) :=
  mapWithProgram (addrsP wsP flP) (getDP (entProgram NB) (inProgram (wordLensProgram.comp (eraseProgram.comp (decoFlatP wsP flP zeroLabP)))) 0)

theorem flatLensP_getD (hfl : ∀ a, flP.run a = flatLetter wl a) (hwl : ∀ a, Cat.wl a = flatLetter wl a) (i : I)
    (a : ℕ) : ((flatLensP wsP flP).run i).getD a 0 = Cat.flatLen (wsP.run i) a := by
  unfold flatLensP
  rw [mapWithProgram_run, addrsP_run wl wsP flP hfl]
  have hF : eraseDecorated ((decoFlatP wsP flP zeroLabP).run i) = flatD wl (wsP.run i) := by
    rw [decoFlatP_run wl wsP flP zeroLabP hfl, eraseDecorated_decoFlat]
  have hflat : ∀ q, Cat.flatLen (wsP.run i) q = (flatWord wl ((wsP.run i).word q)).length := by
    intro q
    unfold PlusCatalogue.flatLen PlusCatalogue.flatW flatWord
    congr 1
    apply List.flatMap_congr
    intro x _
    exact hwl x
  by_cases ha : a < (wsP.run i).length
  · rw [List.getD_eq_getElem _ _ (by simpa using ha)]
    simp only [List.getElem_map, List.getElem_mapIdx, getDP_run, entProgram_run, inProgram_run, Program.comp_run,
      wordLensProgram_run, eraseProgram_run, hF]
    rw [← word_length, hflat]
    have e : (((wsP.run i).take (a + 1)).map (blockLen wl)).sum = flatAddrD wl (wsP.run i) a := by
      unfold flatAddrD
      rw [addrsFrom_eq, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_mapIdx]
      omega
    rw [e, word_flatD]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), hflat,
      WordProgram.word_of_le _ (by omega)]
    rfl

end SymPlGH.Paper.Section14Record
