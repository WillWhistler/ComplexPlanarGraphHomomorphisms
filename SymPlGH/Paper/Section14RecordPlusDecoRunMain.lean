module

public import SymPlGH.Paper.Section14RecordPlusDecoRunVarP
public import SymPlGH.Paper.Section14RecordPlusDecoRunTree
public import SymPlGH.Paper.Section14RecordPlusDecoRunLens
public import SymPlGH.Paper.Section14RecordPlusDecoRunTail
public import SymPlGH.Paper.Section14RecordPlusEntryDecoProgram

/-!
# The decorated program of the expansion `D⁺` of a closed record as a program (Section 14.10, Lemma 14.23)

The decorated program of the expansion of a record is printed by `plusDecoRunP`, labelled by a program of the
labels of the starts of the ribbons (`plusDecoRunP_run`); the decorated program of the walk adds the leaves of their
own of the word nodes (`plusP0RunP`, `plusP0RunP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (faR : Program (WordProgram × ℕ) ℕ (prodBitEncoding programBits NB) NB)
  (fixedP : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB UVB) (optionBitEncoding NB))
  (wlP : Program Letter Word PB (listBitEncoding PB))
  (detSrcP : Program (RTree × (WordProgram × ℕ)) Word (prodBitEncoding rtreeBits (prodBitEncoding programBits NB))
    (listBitEncoding PB))
  (sideP : Program Letter Bool PB BB) (rwP : Program (Bool × ℕ) Letter (prodBitEncoding BB NB) PB)

/-- The context of a label: the leaf and the letter, and the record. -/
abbrev LX : Type := (ℕ × ℕ) × Record

/-- The encoding of the context of a label. -/
abbrev LXB : BitEncoding LX := prodBitEncoding LabB recordData

/-- The record of the context of a label. -/
abbrev lRec : Program LX Record LXB recordData := projectSecond LabB recordData

section Labels

variable (labSP : Program LX ℕ LXB NB)

/-- **The decorated program of the expansion of a record, as a program**, labelled by the program `labSP`. -/
def plusDecoRunP : Program Record DecoProgram recordData decoProgramBits :=
  plusDecoP Cat flLetterP labSP

/-- **The program prints the decorated program of the expansion of a closed record** (`Record.plusDecoProgram`), when
the program of the labels gives the labels of the starts of the ribbons (`Record.plusLab`). -/
theorem plusDecoRunP_run (r : Record) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat r.program = flatD wl r.program)
    (hlab : ∀ i < r.program.length, (∃ c o, r.program.getD i .empty = .letter c o) →
      ∀ k, labSP.run ((i, k), r) = (Record.plusLab Cat wl K r i k).1) :
    (plusDecoRunP Cat flLetterP labSP).run r = Record.plusDecoProgram Cat wl K r :=
  plusDecoP_run Cat wl K flLetterP labSP hfl r hlab hflat

end Labels

/-! ## The decorated program of the walk -/

section P0

variable (labSP : Program LX ℕ LXB NB) (xlabP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB)

/-- The program of the expansion of a record, from the decorated program with the labels `0`. -/
def plusWsRP : Program Record WordProgram recordData (listBitEncoding wordNodeBits) :=
  eraseProgram.comp (plusDecoP Cat flLetterP (natProgram 0))

/-- **The decorated program of the walk on the expansion of a record, as a program**: the decorated program of the
expansion, then the leaves of their own of the word nodes, labelled by `xlabP`. -/
def plusP0RunP : Program Record DecoProgram recordData decoProgramBits :=
  EvenProg.appP (plusDecoRunP Cat flLetterP labSP) (extrasP withCP (plusWsRP Cat flLetterP) xlabP)

/-- **The program prints the decorated program of the walk** (`Record.plusP0`), when `xlabP` gives the variables of
the starts of the runs of the first letters of the leaves (`Record.letterVar`). -/
theorem plusP0RunP_run (r : Record)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : Cat.flat r.program = flatD wl r.program)
    (hlab : ∀ i < r.program.length, (∃ c o, r.program.getD i .empty = .letter c o) →
      ∀ k, labSP.run ((i, k), r) = (Record.plusLab Cat wl K r i k).1)
    (hx : ∀ o, xlabP.run (o, r) = Record.letterVar Cat K r (o, 0)) :
    (plusP0RunP Cat withCP flLetterP labSP xlabP).run r = Record.plusP0 Cat wl K r := by
  unfold plusP0RunP Record.plusP0
  rw [EvenProg.appP_run, plusDecoRunP_run Cat wl K flLetterP labSP r hfl hflat hlab, extrasP_run]
  have hws : (plusWsRP Cat flLetterP).run r = Cat.plusProgram r.program := by
    rw [plusWsRP, Program.comp_run, eraseProgram_run,
      plusDecoP_runG Cat wl flLetterP (natProgram 0) hfl r (fun _ _ => 0) (fun _ _ _ _ => by simp [natProgram_run]) hflat,
      eraseDecorated_plusDeco Cat wl _ r.program hflat]
  rw [hws, hwith]
  congr 1
  unfold extrasOf
  apply List.map_congr_left
  intro e _
  obtain ⟨off, o, c⟩ := e
  cases c <;> simp [Record.extraLab, hx]

end P0

end SymPlGH.Paper.Section14Record
