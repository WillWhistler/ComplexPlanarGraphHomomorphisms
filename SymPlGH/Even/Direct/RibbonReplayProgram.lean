module

public import SymPlGH.Even.Direct.LabelStartsProgram
public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.DerivedAddrsProgram
public import SymPlGH.Even.Direct.Cut.CutBuildTrans
public import SymPlGH.Even.Direct.Compile.CompileProgramLens

/-!
# The ribbon program of the decorated replay as a program

Lemma 14.34 (in its proof, the forward calculation: a letter at the entrance carries its
start variable; the program has polynomial size and is computed in polynomial time) and Lemma 14.37 (no word is
expanded).

The ribbon program of a state (`ribbonProgram`) is the replay of the starts with every letter read through the letter
of its start (`realProgram`), followed by one wrapper per ribbon. The letter of a start (`startLetter`) is the letter of
the drawing at the first position carrying its label, the parity of the turns there undone: the first position is found
by the passes of the label over the replayed program (`labelPos_passes`, `labelStartProgram`), the letter of the drawing
and the parity of the turns by one descent each (`decoLetterAtProgram` in the drawing program and in the replay of the
starts). So the ribbon program is computed by one program from the state (`ribbonReplayP`, `ribbonReplayProgram_run`) without
expanding any word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB TSB sSB ifProgram ifProgram_run optCase optCase_run tableAddr
  tableAddrProgram tableAddrProgram_run decoLetterAtProgram decoLetterAtProgram_run labelStartProgram
  labelStartProgram_run StartsCtx startsCtxB LNB lensProgram lensProgram_run drawingProgProgram drawingProgProgram_run
  drawingAddrProgram drawingAddrProgram_run LabB dCB decoCodeProgram decoCodeProgram_run notP notP_run lensOf
  lensOf_getD drawingAddrTable tableAddr_drawingAddrTable decoLetterAt decoLetterAt_eq)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Record.Direct.CutGraph (decoNodeProgram catNodeP catNodeP_run)
open SymPlGH.Record.Direct.DerivedProg (labelTableProgram labelTableProgram_run ribbonsP ribbonsP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

/-! ## The first position carrying a label -/

/-- **The first position of the drawing carrying a label** by the passes of the label over the replayed program
(Lemma 14.34): at the first ribbon whose replayed word carries the label inside the drawing word, at the first index of
the label. -/
theorem labelPos_passes (p : MacroState) (l : StrandStart) :
    labelPos p l = ((p.1.2.1.map Prod.fst).find? (ribbonHit (labsOf l (labelTable p).1) (labelTable p).2
      (lensOf (drawingProg p)) (drawingAddrTable p))).map (ribbonStart (labsOf l (labelTable p).1)
        (labelTable p).2) := by
  unfold labelPos drawingStarts drawingPositions
  rw [List.find?_flatMap, ← findSome?_ite]
  congr 1
  funext e
  rw [List.find?_map]
  have hN : (lensOf (drawingProg p)).getD (tableAddr (drawingAddrTable p) e) 0 = (macroWord p.1 e).length := by
    rw [lensOf_getD, tableAddr_drawingAddrTable]
    have h := (drawingProg_spec p e).2
    unfold drawingAddr at h
    unfold DecoProgram.len
    rw [← h, ← word_eraseDecorated, List.length_map]
  have hfun : ((fun s : StrandStart => decide (positionLabel p s = some l)) ∘ fun j => ((e, j) : StrandStart)) =
      fun j => (((labelTable p).1.word (tableAddr' (labelTable p).2 e))[j]?).any fun t => t.2.1 == l := by
    funext j
    show decide (positionLabel p (e, j) = some l) = _
    rw [positionLabel_table, decide_map_eq_some]
  rw [hfun, find?_range_any]
  unfold ribbonHit ribbonStart
  rw [labsOf_getD, hN]
  simp only [labSumm]
  by_cases hAB : ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).findIdx (fun t => t.2.1 == l) <
      ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).length ∧
      ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).findIdx (fun t => t.2.1 == l) < (macroWord p.1 e).length
  · simp only [hAB, and_self, ↓reduceIte, decide_true, Option.map_some]
  · simp only [hAB, ↓reduceIte, decide_false, Option.map_none, Bool.false_eq_true]

/-! ## The letter of a start -/

/-- The context of the letters of the starts: the context of the representative starts and the drawing program. -/
abbrev RCtx := StartsCtx × DecoProgram

/-- The bit encoding of the ribbon context. -/
abbrev RCtxB : BitEncoding RCtx := prodBitEncoding startsCtxB decoProgramBits

/-- The context of the letters of the starts of a state. -/
def rctxOf (p : MacroState) : RCtx :=
  ((labelTable p, (lensOf (drawingProg p), (drawingAddrTable p, p.1.2.1.map Prod.fst))), drawingProg p)

/-- **The context of the letters of the starts** as a program. -/
def rctxProgram : Program MacroState RCtx macroStateBits RCtxB :=
  let ribbons : Program MacroState (List ℕ) macroStateBits LNB := (mapFramedList (projectFirst NB NB)).comp ribbonsP
  (labelTableProgram.fanout ((lensProgram.comp drawingProgProgram).fanout (drawingAddrProgram.fanout ribbons))).fanout
    drawingProgProgram

/-- Running the program `rctxProgram` on `p` returns `rctxOf p`. -/
theorem rctxProgram_run (p : MacroState) : rctxProgram.run p = rctxOf p := by
  simp only [rctxProgram, Program.fanout_run, Program.comp_run, labelTableProgram_run, lensProgram_run,
    drawingProgProgram_run, drawingAddrProgram_run, mapFramedList_run, ribbonsP_run]
  rfl

/-- **The letter of a start read off the context**: the letter of the drawing at its first position, dualized when
the turns there are odd. -/
def startLetterT (c : RCtx) (l : StrandStart) : Letter :=
  match (c.1.2.2.2.find? (ribbonHit (labsOf l c.1.1.1) c.1.1.2 c.1.2.1 c.1.2.2.1)).map
      (ribbonStart (labsOf l c.1.1.1) c.1.1.2) with
  | none => (0, false)
  | some r =>
      if ((decoLetterAt c.1.1.1 (tableAddr c.1.1.2 r.1) r.2).map fun t => t.1.2).getD false then
        Letter.dual (((decoLetterAt c.2 (tableAddr c.1.2.2.1 r.1) r.2).map Prod.fst).getD (0, false))
      else ((decoLetterAt c.2 (tableAddr c.1.2.2.1 r.1) r.2).map Prod.fst).getD (0, false)

/-- **The letter of a start read off the context of the state is its letter** (`startLetter`). -/
theorem startLetterT_eq (p : MacroState) (l : StrandStart) : startLetterT (rctxOf p) l = startLetter p l := by
  unfold startLetterT startLetter
  simp only [rctxOf]
  rw [← labelPos_passes]
  cases labelPos p l with
  | none => rfl
  | some r =>
      have hpar : ((decoLetterAt (labelTable p).1 (tableAddr (labelTable p).2 r.1) r.2).map fun t => t.1.2).getD
          false = turnParity p r := by
        unfold turnParity
        rw [← (startsFoldReplay p.strands p.wiring).2, decoLetterAt_eq]
        simp only [ReplayState.words, TableState.toState, List.getElem?_map, Option.map_map]
        rfl
      have hx : ((decoLetterAt (drawingProg p) (tableAddr (drawingAddrTable p) r.1) r.2).map Prod.fst).getD
          (0, false) = ((macroWord p.1 r.1)[r.2]?).getD (0, false) := by
        rw [decoLetterAt_eq, tableAddr_drawingAddrTable, ← (drawingProg_spec p r.1).2, ← word_eraseDecorated]
        simp only [List.getElem?_map, Option.map_map]
        rfl
      simp only [hpar, hx]

/-- **The letter of a start** as a program, input `(l, context)`. -/
def startLetterProgram : Program (StrandStart × RCtx) Letter (prodBitEncoding sSB RCtxB) PB :=
  let I := prodBitEncoding sSB RCtxB
  let l : Program _ StrandStart I sSB := projectFirst _ _
  let c : Program _ RCtx I RCtxB := projectSecond _ _
  let pos : Program _ (Option StrandStart) I (optionBitEncoding sSB) :=
    labelStartProgram.comp (l.fanout ((projectFirst _ _).comp c))
  let J := prodBitEncoding sSB I
  let r : Program _ StrandStart J sSB := projectFirst _ _
  let cJ : Program _ RCtx J RCtxB := c.comp (projectSecond _ _)
  let ts : Program _ TableState J TSB := (projectFirst _ _).comp ((projectFirst _ _).comp cJ)
  let dtab : Program _ (List (ℕ × ℕ)) J tableB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp cJ)))
  let dprog : Program _ DecoProgram J decoProgramBits := (projectSecond _ _).comp cJ
  let re : Program _ ℕ J NB := (projectFirst NB NB).comp r
  let rj : Program _ ℕ J NB := (projectSecond NB NB).comp r
  let parL : Program _ (Option (Letter × (ℕ × ℕ))) J (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (((projectFirst _ _).comp ts).fanout
      ((tableAddrProgram.comp (re.fanout ((projectSecond _ _).comp ts))).fanout rj))
  let xL : Program _ (Option (Letter × (ℕ × ℕ))) J (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (dprog.fanout ((tableAddrProgram.comp (re.fanout dtab)).fanout rj))
  let par : Program _ Bool J BB :=
    optCase parL ((0, false), (0, 0)) ((projectSecond NB BB).comp ((projectFirst PB _).comp (projectFirst LabB J)))
      (constant J BB false)
  let x : Program _ Letter J PB :=
    optCase xL ((0, false), (0, 0)) ((projectFirst PB _).comp (projectFirst LabB J)) (constant J PB (0, false))
  let dx : Program _ Letter J PB := ((projectFirst NB BB).comp x).fanout (notP ((projectSecond NB BB).comp x))
  optCase pos (0, 0) (ifProgram par dx x) (constant I PB (0, false))

/-- Running the program `startLetterProgram` on `(l, c)` returns `startLetterT c l`. -/
theorem startLetterProgram_run (l : StrandStart) (c : RCtx) : startLetterProgram.run (l, c) = startLetterT c l := by
  simp only [startLetterProgram, optCase_run, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, labelStartProgram_run, decoLetterAtProgram_run, tableAddrProgram_run, constant_run, notP_run]
  unfold startLetterT
  simp only [decoLetterAt_eq]
  cases (c.1.2.2.2.find? (ribbonHit (labsOf l c.1.1.1) c.1.1.2 c.1.2.1 c.1.2.2.1)).map
      (ribbonStart (labsOf l c.1.1.1) c.1.1.2) with
  | none => rfl
  | some r =>
      simp only
      cases ((c.1.1.1.word (tableAddr c.1.1.2 r.1))[r.2]?).map DecoLetter.erase <;>
        cases ((c.2.word (tableAddr c.1.2.2.1 r.1))[r.2]?).map DecoLetter.erase <;> rfl

/-! ## The replay of the starts read through the letters of the starts -/

/-- **A node read through the letters of the starts**, at the level of codes: a letter node takes the letter of its
start, in its orientation; any other node is unchanged. -/
def relabelCodeProgram : Program (DecoNode × RCtx) (ℕ × ℕ × ℕ × ℕ × Bool) (prodBitEncoding decoNodeBits RCtxB) dCB :=
  let I := prodBitEncoding decoNodeBits RCtxB
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectFirst _ _)
  let c : Program _ RCtx I RCtxB := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let y : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let z : Program _ ℕ I NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code)))
  let o : Program _ Bool I BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code)))
  let L : Program _ Letter I PB := startLetterProgram.comp ((y.fanout z).fanout c)
  let dL : Program _ Letter I PB := ((projectFirst NB BB).comp L).fanout (notP ((projectSecond NB BB).comp L))
  let L' : Program _ Letter I PB := ifProgram o dL L
  let newCode : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    (constant I NB 1).fanout (((projectFirst NB BB).comp L').fanout (y.fanout (z.fanout
      ((projectSecond NB BB).comp L'))))
  ifProgram (isNatProgram tag 1) newCode code

/-- Running the program `relabelCodeProgram` on `(n, c)` returns `decoNodeCode (DecoNode.mapLetter
(startLetterAt (startLetterT c)) n)`. -/
theorem relabelCodeProgram_run (n : DecoNode) (c : RCtx) :
    relabelCodeProgram.run (n, c) = decoNodeCode (DecoNode.mapLetter (startLetterAt (startLetterT c)) n) := by
  rcases n with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨a, b⟩ | a | ⟨h, a⟩ <;>
    simp [relabelCodeProgram, decoNodeCode, DecoNode.mapLetter, startLetterAt, startLetterProgram_run, Letter.dual, SymPlGH.Record.Direct.dualLetter]

/-- **A node read through the letters of the starts** as a program. -/
def relabelP : Program (DecoNode × RCtx) DecoNode (prodBitEncoding decoNodeBits RCtxB) decoNodeBits :=
  decoNodeProgram relabelCodeProgram (fun i => DecoNode.mapLetter (startLetterAt (startLetterT i.2)) i.1)
    fun i => relabelCodeProgram_run i.1 i.2

/-- Running the program `relabelP` on `(n, c)` returns `DecoNode.mapLetter (startLetterAt
(startLetterT c)) n`. -/
theorem relabelP_run (n : DecoNode) (c : RCtx) :
    relabelP.run (n, c) = DecoNode.mapLetter (startLetterAt (startLetterT c)) n := rfl

/-- **The ribbon program read off the context**: the replay of the starts read through the letters of the starts, then
one wrapper per ribbon. -/
def ribbonCtxProgram : Program RCtx DecoProgram RCtxB decoProgramBits :=
  let nodes : Program RCtx DecoProgram RCtxB decoProgramBits :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let tbl : Program RCtx (List (ℕ × ℕ)) RCtxB tableB :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let names : Program RCtx (List ℕ) RCtxB LNB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
  let wrap : Program (ℕ × RCtx) DecoNode (prodBitEncoding NB RCtxB) decoNodeBits :=
    catNodeP (tableAddrProgram.comp ((entProgram NB).fanout (inProgram tbl))) (natProgram 0)
  (appendFramedList decoNodeBits).comp ((mapWithProgram nodes relabelP).fanout (mapWithProgram names wrap))

/-- **The ribbon program of the decorated replay** as a program (Lemma 14.34). -/
def ribbonReplayP : Program MacroState DecoProgram macroStateBits decoProgramBits := ribbonCtxProgram.comp rctxProgram

/-- **The program of the ribbon program computes it.** -/
theorem ribbonReplayProgram_run (p : MacroState) : ribbonReplayP.run p = ribbonProgram p := by
  have hs : startLetterT (rctxOf p) = startLetter p := funext (startLetterT_eq p)
  simp only [ribbonReplayP, ribbonCtxProgram, Program.comp_run, Program.fanout_run, appendFramedList_run, rctxProgram_run,
    mapWithProgram_run, projectFirst_run, projectSecond_run, relabelP_run, catNodeP_run, tableAddrProgram_run, entProgram_run,
    inProgram_run, natProgram_run, hs]
  unfold ribbonProgram realProgram ribbonWrappers
  simp only [rctxOf, List.map_map]
  rfl

end KeyRuns

end SymPlGH.Record.Direct
