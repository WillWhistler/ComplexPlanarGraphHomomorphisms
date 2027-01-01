module

public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchLabels
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValues
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsProg

/-!
# The labels of the fresh letters of the input references as programs (Section 14.10, proof of Lemma 14.23)

The label of the fresh letter of the source letter `k` of the leaf `o` (`Record.srcLab`) is computed by the search
for the normalised start of a letter (`xlabBendP`, at the letter `(o, k)`; `xlabBendP_srcLab`), and so in the context of
a word node from programs of the leaf and of the letter (`srcLabEXP`, `srcLabEXP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Record.Direct.CompileProg (PB)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))

/-- **The search for the normalised start of a letter gives the label of the fresh letter of a source letter.** -/
theorem xlabBendP_srcLab (r : Record) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat r.program = flatD wl r.program) (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2) (o k : ℕ) :
    (xlabBendP Cat tagCP withCP flLetterP).run ((o, k), r) = (Record.srcLab Cat K r o k).1 := by
  have hs := srL_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith (o, k)
  rw [xlabBendP, startLabelS_record Cat K r _ _ _ hs, getDOptP_run, startOfP_run,
    letterNormS_record Cat K r _ _ _ hs, Option.map_map]
  rfl

variable {I : Type} {eI : BitEncoding I}

/-- **The label of the fresh letter of a source letter in the context of a word node**, from programs of the leaf
`oP` and of the letter `kP` and of the record `rP`. -/
def srcLabEXP (rP : Program I Record eI recordData) (oP kP : Program (EX I) ℕ (EXB eI) NB) :
    Program (EX I) (ℕ × ℕ) (EXB eI) LabB :=
  ((xlabBendP Cat tagCP withCP flLetterP).comp ((oP.fanout kP).fanout (rP.comp (projectSecond _ eI)))).fanout
    (natProgram 0)

theorem srcLabEXP_run (rP : Program I Record eI recordData) (oP kP : Program (EX I) ℕ (EXB eI) NB) (z : EX I)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat (rP.run z.2).program = flatD wl (rP.run z.2).program)
    (htag : tagCP.run (rP.run z.2) = (Record.plusTagged Cat K (rP.run z.2)).2)
    (hwith : withCP.run (rP.run z.2) =
      (Record.plusWith Cat (Record.runStarts Cat K (rP.run z.2)) K (rP.run z.2)).2) :
    (srcLabEXP Cat tagCP withCP flLetterP rP oP kP).run z = Record.srcLab Cat K (rP.run z.2) (oP.run z) (kP.run z) := by
  simp only [srcLabEXP, Program.fanout_run, Program.comp_run, projectSecond_run, natProgram_run]
  rw [xlabBendP_srcLab Cat wl K tagCP withCP flLetterP _ hfl hflat htag hwith]
  rfl

/-- **The label of the fresh letter of a source letter, its variable read as a variable of the private expression by
the program `varProgram`.** -/
def srcLabVarEXP (rP : Program I Record eI recordData) (oP kP : Program (EX I) ℕ (EXB eI) NB)
    (varProgram : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) :
    Program (EX I) (ℕ × ℕ) (EXB eI) LabB :=
  (varProgram.comp (((xlabBendP Cat tagCP withCP flLetterP).comp ((oP.fanout kP).fanout (rP.comp (projectSecond _ eI)))).fanout
    (rP.comp (projectSecond _ eI)))).fanout (natProgram 0)

theorem srcLabVarEXP_run (rP : Program I Record eI recordData) (oP kP : Program (EX I) ℕ (EXB eI) NB)
    (varProgram : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (varOf : Record → ℕ → ℕ)
    (hvar : ∀ v r, varProgram.run (v, r) = varOf r v) (z : EX I)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat (rP.run z.2).program = flatD wl (rP.run z.2).program)
    (htag : tagCP.run (rP.run z.2) = (Record.plusTagged Cat K (rP.run z.2)).2)
    (hwith : withCP.run (rP.run z.2) =
      (Record.plusWith Cat (Record.runStarts Cat K (rP.run z.2)) K (rP.run z.2)).2) :
    (srcLabVarEXP Cat tagCP withCP flLetterP rP oP kP varProgram).run z =
      (varOf (rP.run z.2) (Record.srcLab Cat K (rP.run z.2) (oP.run z) (kP.run z)).1, 0) := by
  simp only [srcLabVarEXP, Program.fanout_run, Program.comp_run, projectSecond_run, natProgram_run, hvar]
  rw [xlabBendP_srcLab Cat wl K tagCP withCP flLetterP _ hfl hflat htag hwith]

end SymPlGH.Paper.Section14Record
