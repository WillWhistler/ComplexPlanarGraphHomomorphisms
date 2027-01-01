module

public import SymPlGH.Even.Direct.Cut.CutStartsSize

/-!
# The letter and the start at a starting end as a program

Lemma 14.23 (the letters carry the start variable of their strand; a start
reader is applied after the stored state, directly on the indicated letter) and Lemma 14.37 (no word is expanded).

The letter at an end is read by one descent of the drawing program (`endLetterProgram`): at an owner the letter of the
word program at its position, at a port position the stored ribbon letter at the place of the position on the ribbon,
dualized at a dual port. The start of a strand from a place on a ribbon is the label of the letter of the replayed
program of the starts there (`portStartProgram`). Together they compute the letter and the start at an end represented
by a place on a ribbon (`startLetterPortProgram`, `startLetterPortProgram_run`), without the decorated program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run

/-! ## The context of the letters -/

/-- The context of the letters: the drawing program, the nodes and the context of the starts. -/
abbrev LCtx := DecoProgram × (List MacroVertex × SCtx)

/-- The bit encoding of the letter context. -/
abbrev lCtxB : BitEncoding LCtx := prodBitEncoding decoProgramBits (prodBitEncoding (listBitEncoding vertB) sCtxB)

/-- The context of the letters of a state. -/
def lCtxOf (p : MacroState) : LCtx := (drawingProg p, (p.1.2.2, sCtxOf p))

/-- **The context of the letters** as a program. -/
def lCtxProgram : Program MacroState LCtx macroStateBits lCtxB :=
  let vs : Program MacroState (List MacroVertex) macroStateBits (listBitEncoding vertB) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp (projectFirst _ _))
  drawingProgProgram.fanout (vs.fanout sCtxProgram)

/-- Running the program `lCtxProgram` on `p` returns `lCtxOf p`. -/
theorem lCtxProgram_run (p : MacroState) : lCtxProgram.run p = lCtxOf p := by
  simp only [lCtxProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, sCtxProgram_run]
  rfl

/-! ## The letter at an end -/

/-- The letter at a position of a word of a program, the empty letter off the word. -/
theorem letter_getD_erase (l : List DecoLetter) (j : ℕ) :
    (((l[j]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1 = (l.map Prod.fst).getD j (0, false) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

/-- The letter at an end in the form of the program. -/
def endLetterT (c : LCtx) : CEnd → Letter
  | .own x _ => ((((c.1.word (min x.1 c.2.2.2.2.2))[x.2]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1
  | .term v k i =>
      if ((c.2.1.getD v (.inl 0, [])).2.getD k (0, false)).2 then
        dualLetter ((((c.1.word (tableAddr c.2.2.2.2.1.2 ((c.2.1.getD v (.inl 0, [])).2.getD k (0, false)).1))[
          portLenT c.2.2 ((c.2.1.getD v (.inl 0, [])).2.getD k (0, false)) - 1 - i]?).map DecoLetter.erase).getD
            ((0, false), (0, 0))).1
      else ((((c.1.word (tableAddr c.2.2.2.2.1.2 ((c.2.1.getD v (.inl 0, [])).2.getD k (0, false)).1))[i]?).map
        DecoLetter.erase).getD ((0, false), (0, 0))).1

/-- **The letter at an end from the drawing program is its letter in the word program of the state.** -/
theorem endLetterT_lCtxOf (p : MacroState) (s : CEnd) : endLetterT (lCtxOf p) s = endRawLetter p s := by
  cases s with
  | own x b =>
      show (((((drawingProg p).word (min x.1 p.1.1.length))[x.2]?).map DecoLetter.erase).getD
        ((0, false), (0, 0))).1 = Expr.letterOf p.1.1 x
      rw [letter_getD_erase, word_eraseDecorated, drawingProg_word_min]
      rfl
  | term v k i =>
      have hw : ((drawingProg p).word (tableAddr (drawingAddrTable p) (portOf p v k).1)).map Prod.fst =
          macroWord p.1 (portOf p v k).1 := by
        rw [word_eraseDecorated, tableAddr_drawingAddrTable, drawingProg_word_min]
        rfl
      have hn : portLenT (sCtxOf p) (portOf p v k) = portLen p (portOf p v k) := portLen_eq_lens p _
      show (if (portOf p v k).2 then
          dualLetter (((((drawingProg p).word (tableAddr (drawingAddrTable p) (portOf p v k).1))[
            portLenT (sCtxOf p) (portOf p v k) - 1 - i]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1
        else (((((drawingProg p).word (tableAddr (drawingAddrTable p) (portOf p v k).1))[i]?).map
          DecoLetter.erase).getD ((0, false), (0, 0))).1) = endRawLetter p (.term v k i)
      rw [hn, letter_getD_erase, letter_getD_erase, hw]
      simp only [endRawLetter, portLetter, ribbonPos]
      cases (portOf p v k).2 <;> rfl

/-- The letter of a labelled letter, dualized on a flag. -/
def dualIfProgram {I : Type} {eI : BitEncoding I} (b : Program I Bool eI BB) (a : Program I Letter eI PB) :
    Program I Letter eI PB :=
  ifProgram b (((projectFirst NB BB).comp a).fanout (notP ((projectSecond NB BB).comp a))) a

/-- Running the program `dualIfProgram b a` on `i` returns `if b.run i then dualLetter (a.run i) else
a.run i`. -/
@[simp] theorem dualIfProgram_run {I : Type} {eI : BitEncoding I} (b : Program I Bool eI BB) (a : Program I Letter eI PB)
    (i : I) : (dualIfProgram b a).run i = if b.run i then dualLetter (a.run i) else a.run i := by
  simp only [dualIfProgram, ifProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, notP_run]

/-- The code of an end as a program. -/
def cEndCodeProgram : Program CEnd (ℕ × ℕ × ℕ × ℕ) cEndBits cEndCodeBits :=
  Program.ofEncodedWord cEndCodeBits (encodeAsBits cEndBits) CEnd.code fun _ => rfl

/-- Running the program `cEndCodeProgram` on `s` returns `s.code`. -/
@[simp] theorem cEndCodeProgram_run (s : CEnd) : cEndCodeProgram.run s = s.code := rfl

/-- The input of the end letter program: an end with the letter context. -/
abbrev ELIn := CEnd × LCtx
/-- The bit encoding of the input of the end letter program. -/
abbrev eLInB : BitEncoding ELIn := prodBitEncoding cEndBits lCtxB

/-- **The letter at an end**, input `(s, ctx)`: one descent of the drawing program. -/
def endLetterProgram : Program ELIn Letter eLInB PB :=
  let I := eLInB
  let cd : Program _ (ℕ × ℕ × ℕ × ℕ) I cEndCodeBits := cEndCodeProgram.comp (projectFirst _ _)
  let n1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp cd)
  let n2 : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp cd))
  let n3 : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp cd))
  let c : Program _ LCtx I lCtxB := projectSecond _ _
  let dp : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp c
  let sc : Program _ SCtx I sCtxB := (projectSecond _ sCtxB).comp ((projectSecond _ _).comp c)
  let lt : Program _ (List ℕ × List (ℕ × ℕ)) I (prodBitEncoding LNB tableB) :=
    (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sc))
  let L : Program _ ℕ I NB := (projectSecond _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sc))
  let letterAt (a j : Program _ ℕ I NB) : Program _ Letter I PB :=
    (projectFirst PB _).comp ((optionGetD LabB ((0, false), (0, 0))).comp (decoLetterAtProgram.comp
      (dp.fanout (a.fanout j))))
  -- at an owner: the letter of the word program at the position
  let ownL : Program _ Letter I PB := letterAt (minNatural.comp (n1.fanout L)) n2
  -- at a port position: the stored ribbon letter at its place, dualized at a dual port
  let vtx : Program _ MacroVertex I vertB :=
    (selectFramedListGetD vertB (.inl 0, [])).comp
      (n1.fanout ((projectFirst _ sCtxB).comp ((projectSecond _ _).comp c)))
  let q : Program _ (ℕ × Bool) I PB :=
    (selectFramedListGetD PB (0, false)).comp (n2.fanout ((projectSecond _ RB).comp vtx))
  let n : Program _ ℕ I NB := portLenProgram.comp (q.fanout lt)
  let b : Program _ Bool I BB := (projectSecond NB BB).comp q
  let j : Program _ ℕ I NB := ifProgram b (subtract.comp ((subtract.comp (n.fanout (constant I NB 1))).fanout n3)) n3
  let a : Program _ ℕ I NB :=
    tableAddrProgram.comp (((projectFirst NB BB).comp q).fanout ((projectSecond LNB tableB).comp lt))
  ifProgram (eqP ((projectFirst NB _).comp cd) (constant I NB 0)) ownL (dualIfProgram b (letterAt a j))

/-- Running the program `endLetterProgram` on `(s, c)` returns `endLetterT c s`. -/
theorem endLetterProgram_run (s : CEnd) (c : LCtx) : endLetterProgram.run (s, c) = endLetterT c s := by
  obtain ⟨dp, vs, ts, sts, ⟨lens, tbl⟩, L⟩ := c
  cases s with
  | own x bo =>
      simp only [endLetterProgram, ifProgram_run, eqP_run, Program.comp_run, projectFirst_run, projectSecond_run,
        cEndCodeProgram_run, CEnd.code, constant_run, Program.fanout_run, optionGetD_run, decoLetterAtProgram_run,
        minNatural_run, endLetterT, decide_true]
      rfl
  | term v k i =>
      simp only [endLetterProgram, ifProgram_run, eqP_run, Program.comp_run, projectFirst_run, projectSecond_run,
        cEndCodeProgram_run, CEnd.code, constant_run, Program.fanout_run, dualIfProgram_run, optionGetD_run,
        decoLetterAtProgram_run, tableAddrProgram_run, selectFramedListGetD_run, portLenProgram_run, subtract_run,
        endLetterT, portLenT, List.getD_eq_getElem?_getD]
      split_ifs <;> first | rfl | simp_all

/-! ## The start at a place on a ribbon -/

/-- The start at a place on a ribbon in the form of the program: the label of the letter of the replayed program of
the starts there. -/
def portStartT (c : LCtx) (ej : ℕ × ℕ) : ℕ × ℕ :=
  ((((c.2.2.1.1.word (tableAddr c.2.2.1.2 ej.1))[ej.2]?).map DecoLetter.erase).getD ((0, false), (0, 0))).2

/-- **The start from the replayed program of the starts is the start of the representative.** -/
theorem portStartT_lCtxOf (p : MacroState) (e j : ℕ) : portStartT (lCtxOf p) (e, j) = repStart p (.port e j) := by
  show (((((labelTable p).1.word (tableAddr (labelTable p).2 e))[j]?).map DecoLetter.erase).getD
    ((0, false), (0, 0))).2 = (positionLabel p (e, j)).getD (0, 0)
  rw [positionLabel_table]
  have ht : tableAddr (labelTable p).2 e = tableAddr' (labelTable p).2 e := rfl
  rw [ht]
  cases ((labelTable p).1.word (tableAddr' (labelTable p).2 e))[j]? <;> rfl

/-- The input of the piece start program: a pair of numbers with the letter context. -/
abbrev PSIn := (ℕ × ℕ) × LCtx
/-- The bit encoding of the input of the piece start program. -/
abbrev pSInB : BitEncoding PSIn := prodBitEncoding (prodBitEncoding NB NB) lCtxB

/-- **The start at a place on a ribbon**, input `((e, j), ctx)`: one descent of the replayed program of the starts. -/
def portStartProgram : Program PSIn (ℕ × ℕ) pSInB (prodBitEncoding NB NB) :=
  let I := pSInB
  let e : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let j : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let ts : Program _ TableState I TSB :=
    (projectFirst TSB _).comp ((projectSecond _ sCtxB).comp ((projectSecond decoProgramBits _).comp
      (projectSecond _ _)))
  (projectSecond PB _).comp ((optionGetD LabB ((0, false), (0, 0))).comp (decoLetterAtProgram.comp
    (((projectFirst _ _).comp ts).fanout ((tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))).fanout j))))

/-- Running the program `portStartProgram` on `((e, j), c)` returns `portStartT c (e, j)`. -/
theorem portStartProgram_run (e j : ℕ) (c : LCtx) : portStartProgram.run ((e, j), c) = portStartT c (e, j) := by
  simp only [portStartProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionGetD_run, decoLetterAtProgram_run, tableAddrProgram_run, portStartT]

/-! ## The letter and the start -/

/-- The input of the start letter program: a state, an end and a pair of numbers. -/
abbrev SLIn := MacroState × (CEnd × (ℕ × ℕ))
/-- The bit encoding of the input of the start letter program. -/
abbrev sLInB : BitEncoding SLIn := prodBitEncoding macroStateBits (prodBitEncoding cEndBits (prodBitEncoding NB NB))

/-- **The letter and the start at an end represented by a place on a ribbon** (Lemma 14.34), input `(state, (s, (e,
j)))`: the letter of the end and the label of the place `(e, j)` in the replay of the starts. -/
def startLetterPortProgram : Program SLIn (Letter × (ℕ × ℕ)) sLInB LabB :=
  let I := sLInB
  let c : Program _ LCtx I lCtxB := lCtxProgram.comp (projectFirst _ _)
  let s : Program _ CEnd I cEndBits := (projectFirst _ _).comp (projectSecond _ _)
  let ej : Program _ (ℕ × ℕ) I (prodBitEncoding NB NB) := (projectSecond _ _).comp (projectSecond _ _)
  (endLetterProgram.comp (s.fanout c)).fanout (portStartProgram.comp (ej.fanout c))

/-- **The program computes the letter and the start at an end from a place of its strand on a ribbon.** -/
theorem startLetterPortProgram_run (p : MacroState) (s : CEnd) (e j : ℕ) :
    startLetterPortProgram.run (p, (s, (e, j))) = startLetterOf p s (.port e j) := by
  simp only [startLetterPortProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    lCtxProgram_run, endLetterProgram_run, portStartProgram_run, endLetterT_lCtxOf, portStartT_lCtxOf]
  rfl

end SymPlGH.Record.Direct.CutGraph
