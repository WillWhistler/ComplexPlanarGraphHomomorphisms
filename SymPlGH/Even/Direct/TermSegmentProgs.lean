module

public import SymPlGH.Even.Direct.Compile.CompileProgramBasic
public import SymPlGH.Even.Direct.Compile.CompileProgramLens
public import SymPlGH.Even.Direct.Compile.CompileProgramCutsIter
public import SymPlGH.Evaluation.Odd.Record.TokenWalkP

/-!
# The programs of the segment of the terms of a walk read at a reference tuple

Lemmas 14.36 and 14.37 (Section 12), at the lifts of the letters (Lemma 14.37).

The segment of the terms (`termSegment`) reads a context with a tuple through a program `yP` giving the context with
the codes of the tuple (`termYP`, `termYP_run`), the positions of the tokens (`termRangeProgram`, `termRangeProgram_range`), the
lengths of the nodes of the typed program (`termLensProgram`, `termLensProgram_getD`) and the word tokens at the codes of the
reference tuple (`termWordProgram`, `termWordProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
section Progs

variable {Context : Type} {bits : BitEncoding Context} {q dc : ℕ}

/-- **A context with the codes of a tuple**: the context and the codes read by `codesP`. -/
def termYP (codesP : Program (Context × List (Fin q)) (List (Fin dc))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding dc))) :
    Program (Context × List (Fin q)) (Context × List (Fin dc))
      (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
      (prodBitEncoding bits (listBitEncoding (finBitEncoding dc))) :=
  (projectFirst _ _).fanout codesP

/-- Running the program `termYP codesP` on `(x, l)` returns `(x, codesP.run (x, l))`. -/
@[simp] theorem termYP_run (codesP : Program (Context × List (Fin q)) (List (Fin dc))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding dc)))
    (x : Context) (l : List (Fin q)) : (termYP codesP).run (x, l) = (x, codesP.run (x, l)) := by
  simp [termYP]

/-- **The positions of the tokens** of a list of tokens of a context. -/
def termRangeProgram (toksP : Program Context (List CToken) bits (listBitEncoding ctokenBits)) :
    Program Context (List ℕ) bits (listBitEncoding NB) :=
  (EvenProg.rangeOfProgram ctokenBits).comp toksP

/-- Running the program `termRangeProgram toksP` on `x` returns `List.range (toksP.run x).length`. -/
theorem termRangeProgram_run (toksP : Program Context (List CToken) bits (listBitEncoding ctokenBits)) (x : Context) :
    (termRangeProgram toksP).run x = List.range (toksP.run x).length := by
  simp [termRangeProgram]

/-- **The positions of the tokens are the range of their number** (the hypothesis `hr` of the segment of the terms). -/
theorem termRangeProgram_range (toksP : Program Context (List CToken) bits (listBitEncoding ctokenBits)) (x : Context) :
    (termRangeProgram toksP).run x = List.range ((termRangeProgram toksP).run x).length := by
  rw [termRangeProgram_run, List.length_range]

/-- **The lengths of the nodes of a program of a context**, in one pass (`lensProgram`). -/
def termLensProgram (PTP : Program Context DecoProgram bits decoProgramBits) :
    Program Context (List ℕ) bits (listBitEncoding NB) :=
  CompileProg.lensProgram.comp PTP

/-- **The lengths of the nodes of the program are read at the nodes** (the hypothesis `hlens` of the segment of the
terms, at the typed program `PTP`). -/
theorem termLensProgram_getD (PTP : Program Context DecoProgram bits decoProgramBits) (x : Context) (a : ℕ) :
    ((termLensProgram PTP).run x).getD a 0 = (PTP.run x).len a := by
  rw [termLensProgram, Program.comp_run, CompileProg.lensProgram_run]
  exact CompileProg.lensOf_getD _ a

end Progs

section Word

variable {I : Type} {eI : BitEncoding I} {q d : ℕ}
  (tokP : Program ((I × List (Fin d)) × ℕ) Bool
    (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB) BB)
  (codesP : Program (I × List (Fin q)) (List (Fin d)) (prodBitEncoding eI (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))
  (z0P : Program I (List (Fin q)) eI (listBitEncoding (finBitEncoding q)))

/-- **The word tokens at the codes of the reference tuple**: the program of the token of a leaf (`tdWordTokP`) at the
codes of the tuple `z0P`. -/
def termWordProgram : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB :=
  tokP.comp (((projectFirst _ _).fanout (codesP.comp ((projectFirst _ _).fanout (z0P.comp (projectFirst _ _))))).fanout
    (projectSecond _ _))

/-- Running the program `termWordProgram tokP codesP z0P` on `(x, p)` returns `tokP.run ((x, codesP.run
(x, z0P.run x)), p)`. -/
theorem termWordProgram_run (x : I) (p : ℕ) :
    (termWordProgram tokP codesP z0P).run (x, p) = tokP.run ((x, codesP.run (x, z0P.run x)), p) := by
  simp [termWordProgram]

end Word

end SymPlGH.Record.Direct
