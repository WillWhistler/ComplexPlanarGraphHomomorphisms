module

public import SymPlGH.Even.Direct.Core.CoreSweepCap
public import SymPlGH.Even.Direct.Core.CoreTag1
public import SymPlGH.Even.Direct.Core.CoreTag3ReadProg
public import SymPlGH.Even.Direct.Core.CoreChordWrite

/-!
# The move of tag 1 as one program

Lemmas 14.9, 14.23 and 14.34. The black bigon
move (`ReplayTable.tag1State`) reads the live map at its darts `d`, `e = face d`, the bare corners `bx` and `ay` and
the vertices of `d` and `e` (`T1Ctx`, `t1Ctx`), and the drawing data of a table at them. On a state with a ledger, a
table and these darts it is one program (`tag1Program`): the preparation (`t1M₈P`), the endpoints and the interval of the
sweep, the sweep as a bounded fold (`t1FoldProgram`), the closing of the face and the merges of the two-leg COPY nodes
(`t1WriteProgram`), the events of the move (`t1EventsProgram`), and the ledger times the inverse of the ledger of `q`
(`tag1Program_run`). Read off a state and a row (`t1CtxProgram`, `readDataTabProgram`) it is the move of tag 1 at the state and the row
(`tag1CP`, `tag1CP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run notP notP_run)

/-! ## Events and states -/

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **The events of a clearing step on a drawing** (`clearStepEvents`). -/
def clearStepEventsProgram (m : Program I Macro eI MB) (b kk : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB)
    (links : Program I (List StripLink) eI linksB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let ts := clearChainProgram b kk os (natProgram 0)
  ifProgram (isNilProgram links) (constant _ _ [])
    (clearEventsProgram (evCtxProgram m b kk (addP (natMulProgram (natProgram 2) (lengthProgram os)) (natProgram 1))) links ts (sweepNameProgram b kk (natProgram 0))
      (chainOutProgram (sweepNameProgram b kk (natProgram 0)) ts))

/-- Running the program `clearStepEventsProgram m b kk os links` on `i` returns `clearStepEvents (m.run i)
(b.run i) (kk.run i) (os.run i) (links.run i)`. -/
theorem clearStepEventsProgram_run (m : Program I Macro eI MB) (b kk : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB)
    (links : Program I (List StripLink) eI linksB) (i : I) :
    (clearStepEventsProgram m b kk os links).run i =
      clearStepEvents (m.run i) (b.run i) (kk.run i) (os.run i) (links.run i) := by
  unfold clearStepEvents
  by_cases h : links.run i = []
  · simp [clearStepEventsProgram, h]
  · simp only [clearStepEventsProgram, ifProgram_run, isNilProgram_run, h, decide_false, Bool.false_eq_true, ↓reduceIte, clearEventsProgram_run,
      evCtxProgram_run, evCtx_len, evCtx_tmp, addP_run, natMulProgram_run, natProgram_run, lengthProgram_run, clearChainProgram_run, sweepNameProgram_run,
      chainOutProgram_run]
    rfl

/-- **The events of a clearing step along the chain named in the order of the crossing** (`clearStepEventsRev`). -/
def clearStepEventsRevProgram (m : Program I Macro eI MB) (b kk : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB)
    (links : Program I (List StripLink) eI linksB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let ts := clearChainRevProgram b kk os
  ifProgram (isNilProgram links) (constant _ _ [])
    (clearEventsProgram (evCtxProgram m b kk (addP (natMulProgram (natProgram 2) (lengthProgram os)) (natProgram 1))) links ts (sweepNameProgram b kk (natProgram 0))
      (chainOutProgram (sweepNameProgram b kk (natProgram 0)) ts))

/-- Running the program `clearStepEventsRevProgram m b kk os links` on `i` returns the value of
`ReplayTable.clearStepEventsRev` given in the statement. -/
theorem clearStepEventsRevProgram_run (m : Program I Macro eI MB) (b kk : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB)
    (links : Program I (List StripLink) eI linksB) (i : I) :
    (clearStepEventsRevProgram m b kk os links).run i =
      ReplayTable.clearStepEventsRev (m.run i) (b.run i) (kk.run i) (os.run i) (links.run i) := by
  unfold ReplayTable.clearStepEventsRev
  by_cases h : links.run i = []
  · simp [clearStepEventsRevProgram, h]
  · simp only [clearStepEventsRevProgram, ifProgram_run, isNilProgram_run, h, decide_false, Bool.false_eq_true, ↓reduceIte,
      clearEventsProgram_run, evCtxProgram_run, evCtx_len, evCtx_tmp, addP_run, natMulProgram_run, natProgram_run, lengthProgram_run,
      clearChainRevProgram_run, sweepNameProgram_run, chainOutProgram_run]
    rfl

/-- **The replay state after a move** (`MacroState.afterMove`): the new drawing, the events appended, the starts and
the probes kept, and the nesting record of the new drawing. -/
def afterMoveProgram (s : Program I MacroState eI MSB) (d' : Program I Macro eI MB)
    (events : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits)) : Program I MacroState eI MSB :=
  let rest := (projectSecond MB _).comp s
  let wiring := (projectFirst _ _).comp rest
  let strands := (projectFirst _ _).comp ((projectSecond _ _).comp rest)
  let probes := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp rest))
  d'.fanout ((appP wiring events).fanout (strands.fanout (probes.fanout (nestingOfProgram.comp d'))))

/-- Running the program `afterMoveProgram s d' events` on `i` returns `(s.run i).afterMove (d'.run i)
(events.run i)`. -/
@[simp] theorem afterMoveProgram_run (s : Program I MacroState eI MSB) (d' : Program I Macro eI MB)
    (events : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits)) (i : I) :
    (afterMoveProgram s d' events).run i = (s.run i).afterMove (d'.run i) (events.run i) := by
  simp [afterMoveProgram, MacroState.afterMove]

end Generic

/-- The head with default is the entry at zero with default. -/
theorem headD_eq_getD {α : Type} (l : List α) (a : α) : l.headD a = l.getD 0 a :=
  List.headD_eq_getD

/-- The head of the tail with default is the entry at one with default. -/
theorem drop_one_headD {α : Type} (l : List α) (a : α) : (l.drop 1).headD a = l.getD 1 a := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl

/-! ## The darts of the move -/

/-- **The darts the move of tag 1 reads off the live map**: the dart `d`, `e = face d`, the bare corner `bx` before
the pair of `e` and the bare corner `ay` two after `e`, each with its face, shore, name and vertex. -/
abbrev T1Ctx := DartCtx × (DartCtx × (DartCtx × DartCtx))

/-- The encoding of the darts the move of tag 1 reads. -/
abbrev t1CB : BitEncoding T1Ctx := prodBitEncoding dartCB (prodBitEncoding dartCB (prodBitEncoding dartCB dartCB))

/-- The darts the move of tag 1 at the black bigon `d` reads. -/
def t1Ctx (M : LiveMap) (d : ℕ) : T1Ctx :=
  (dartCtx M d, dartCtx M (M.face d), dartCtx M (M.rotBefore (M.pair (M.face d))),
    dartCtx M (M.rot (M.rot (M.face d))))

/-- **The input of the move of tag 1**: the state with its ledger, the table of its drawing data and the darts. -/
abbrev T1In (G : Type) [CommGroup G] (k : ℕ) := (MacroState × ScalarLedger G k) × (DataTab × T1Ctx)

/-- The encoding of the input of the move of tag 1. -/
abbrev t1InB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (T1In G k) :=
  prodBitEncoding (prodBitEncoding MSB (scalarLedgerBits G k)) (prodBitEncoding dTB t1CB)

section Stages

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The state. -/
def t1S : Program (T1In G k) MacroState (t1InB G k) MSB := (projectFirst MSB _).comp (projectFirst _ _)
/-- The ledger of the state. -/
def t1Led : Program (T1In G k) (ScalarLedger G k) (t1InB G k) (scalarLedgerBits G k) :=
  (projectSecond MSB _).comp (projectFirst _ _)
/-- The table of drawing data. -/
def t1T : Program (T1In G k) DataTab (t1InB G k) dTB := (projectFirst dTB _).comp (projectSecond _ _)
/-- The darts the move reads. -/
def t1C : Program (T1In G k) T1Ctx (t1InB G k) t1CB := (projectSecond dTB _).comp (projectSecond _ _)
/-- The dart `d`. -/
def t1D : Program (T1In G k) DartCtx (t1InB G k) dartCB := (projectFirst dartCB _).comp t1C
/-- The dart `e = face d`. -/
def t1E : Program (T1In G k) DartCtx (t1InB G k) dartCB :=
  (projectFirst dartCB _).comp ((projectSecond dartCB _).comp t1C)
/-- The bare corner `bx`. -/
def t1Bx : Program (T1In G k) DartCtx (t1InB G k) dartCB :=
  (projectFirst dartCB dartCB).comp ((projectSecond dartCB _).comp ((projectSecond dartCB _).comp t1C))
/-- The bare corner `ay`. -/
def t1Ay : Program (T1In G k) DartCtx (t1InB G k) dartCB :=
  (projectSecond dartCB dartCB).comp ((projectSecond dartCB _).comp ((projectSecond dartCB _).comp t1C))
/-- The drawing. -/
def t1M : Program (T1In G k) Macro (t1InB G k) MB := (projectFirst MB _).comp t1S
/-- The fresh base of the state. -/
def t1B : Program (T1In G k) ℕ (t1InB G k) NB := freshBaseProgram t1S
/-- The empty word: the length of the word program of the state. -/
def t1E₀ : Program (T1In G k) ℕ (t1InB G k) NB := lengthProgram (wordsP t1M)
/-- The slot `j` of the step `kk`. -/
def t1Sw (kk j : ℕ) : Program (T1In G k) ℕ (t1InB G k) NB := sweepNameProgram t1B (natProgram kk) (natProgram j)
/-- The host ribbon read at a dart. -/
def t1HostIn (x : Program (T1In G k) ℕ (t1InB G k) NB) : Program (T1In G k) ℕ (t1InB G k) NB :=
  ddHostInProgram (tabAtProgram t1T x)
/-- The root of the stem at a dart. -/
def t1Root (x : Program (T1In G k) ℕ (t1InB G k) NB) : Program (T1In G k) ℕ (t1InB G k) NB := ddRootProgram (tabAtProgram t1T x)
/-- The stem at a dart. -/
def t1Stem (x : Program (T1In G k) ℕ (t1InB G k) NB) : Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  ddStemProgram (tabAtProgram t1T x)
/-- The fringe leaves at a dart. -/
def t1Fringe (x : Program (T1In G k) ℕ (t1InB G k) NB) : Program (T1In G k) (List FringeLeaf) (t1InB G k) fLsB :=
  ddFringeProgram (tabAtProgram t1T x)
/-- The COPY legs at a vertex. -/
def t1Legs (x : Program (T1In G k) ℕ (t1InB G k) NB) : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  ddLegsProgram (tabAtProgram t1T x)

/-- Running the program `t1S` on `y` returns `y.1.1`. -/
@[simp] theorem t1S_run (y : T1In G k) : t1S.run y = y.1.1 := rfl
/-- Running the program `t1Led` on `y` returns `y.1.2`. -/
@[simp] theorem t1Led_run (y : T1In G k) : t1Led.run y = y.1.2 := rfl
/-- Running the program `t1T` on `y` returns `y.2.1`. -/
@[simp] theorem t1T_run (y : T1In G k) : t1T.run y = y.2.1 := rfl
/-- Running the program `t1D` on `y` returns `y.2.2.1`. -/
@[simp] theorem t1D_run (y : T1In G k) : t1D.run y = y.2.2.1 := rfl
/-- Running the program `t1E` on `y` returns `y.2.2.2.1`. -/
@[simp] theorem t1E_run (y : T1In G k) : t1E.run y = y.2.2.2.1 := rfl
/-- Running the program `t1Bx` on `y` returns `y.2.2.2.2.1`. -/
@[simp] theorem t1Bx_run (y : T1In G k) : t1Bx.run y = y.2.2.2.2.1 := rfl
/-- Running the program `t1Ay` on `y` returns `y.2.2.2.2.2`. -/
@[simp] theorem t1Ay_run (y : T1In G k) : t1Ay.run y = y.2.2.2.2.2 := rfl
/-- Running the program `t1M` on `y` returns `y.1.1.1`. -/
@[simp] theorem t1M_run (y : T1In G k) : t1M.run y = y.1.1.1 := rfl
/-- Running the program `t1B` on `y` returns `y.1.1.freshBase`. -/
@[simp] theorem t1B_run (y : T1In G k) : t1B.run y = y.1.1.freshBase := by simp [t1B]
/-- Running the program `t1E₀` on `y` returns `y.1.1.1.1.length`. -/
@[simp] theorem t1E₀_run (y : T1In G k) : t1E₀.run y = y.1.1.1.1.length := by simp [t1E₀]
/-- Running the program `t1Sw kk j` on `y` returns `sweepName y.1.1.freshBase kk j`. -/
@[simp] theorem t1Sw_run (kk j : ℕ) (y : T1In G k) : (t1Sw kk j).run y = sweepName y.1.1.freshBase kk j := by
  simp [t1Sw]
/-- Running the program `t1HostIn x` on `y` returns `tabHostIn y.2.1 (x.run y)`. -/
@[simp] theorem t1HostIn_run (x : Program (T1In G k) ℕ (t1InB G k) NB) (y : T1In G k) :
    (t1HostIn x).run y = tabHostIn y.2.1 (x.run y) := by simp [t1HostIn, tabHostIn]
/-- Running the program `t1Root x` on `y` returns `tabRoot y.2.1 (x.run y)`. -/
@[simp] theorem t1Root_run (x : Program (T1In G k) ℕ (t1InB G k) NB) (y : T1In G k) :
    (t1Root x).run y = tabRoot y.2.1 (x.run y) := by simp [t1Root, tabRoot]
/-- Running the program `t1Stem x` on `y` returns `tabStem y.2.1 (x.run y)`. -/
@[simp] theorem t1Stem_run (x : Program (T1In G k) ℕ (t1InB G k) NB) (y : T1In G k) :
    (t1Stem x).run y = tabStem y.2.1 (x.run y) := by simp [t1Stem, tabStem]
/-- Running the program `t1Fringe x` on `y` returns `tabFringe y.2.1 (x.run y)`. -/
@[simp] theorem t1Fringe_run (x : Program (T1In G k) ℕ (t1InB G k) NB) (y : T1In G k) :
    (t1Fringe x).run y = tabFringe y.2.1 (x.run y) := by simp [t1Fringe, tabFringe]
/-- Running the program `t1Legs x` on `y` returns `tabLegs y.2.1 (x.run y)`. -/
@[simp] theorem t1Legs_run (x : Program (T1In G k) ℕ (t1InB G k) NB) (y : T1In G k) :
    (t1Legs x).run y = tabLegs y.2.1 (x.run y) := by simp [t1Legs, tabLegs]

/-! ## The preparation -/

/-- The other legs of the COPY node of `x` (`ReplayTable.tag1OthersX`). -/
def t1OsxProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  let r := dropP (natProgram 1) (rotateAtProgram (t1Root (dcI t1D)) (t1Legs (dcV t1D)))
  takeP (subP (lengthProgram r) (natProgram 1)) r

/-- The other legs of the COPY node of `y` (`ReplayTable.tag1OthersY`). -/
def t1OsyProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  dropP (natProgram 2) (rotateAtProgram (t1Root (dcI t1E)) (t1Legs (dcV t1E)))

/-- The stem of `d` after the pass of its corner (`passLinks`). -/
def t1LaProgram : Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  ifProgram (isNilProgram (t1Fringe (dcI t1D))) (t1Stem (dcI t1D)) (appP (t1Stem (dcI t1D))
    (singleProgram ((t1Sw 0 1).fanout ((t1Sw 0 2).fanout ((t1Sw 0 0).fanout (constant _ BB true))))))

/-- The new legs of the second clearing at `x`. -/
def t1RestxProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  revProgram (chainNewsProgram (clearChainProgram t1B (natProgram 2) (revProgram t1OsxProgram) (natProgram 2)))

/-- The new legs of the first clearing at `y`. -/
def t1RestyProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  revProgram (chainNewsProgram (clearChainProgram t1B (natProgram 5) (revProgram t1OsyProgram) (natProgram 0)))

/-- The drawing with the two COPY nodes of the bare corners and the two reordered COPY nodes. -/
def t1M₃P (C : CoreLabels) : Program (T1In G k) Macro (t1InB G k) MB :=
  permCopyPC C (permCopyPC C (insertHostCopyProgram C (insertHostCopyProgram C (extendEmptyProgram.comp t1M) (dcS t1D)
      (legNameProgram (dcN t1Bx)) (t1HostIn (dcI t1Bx)) (hostNameProgram (dcN t1Bx)) (t1Sw 0 3)) (dcS t1E) (legNameProgram (dcN t1Ay))
      (t1HostIn (dcI t1Ay)) (hostNameProgram (dcN t1Ay)) (t1Sw 0 4))
    (t1Legs (dcV t1D)) (rotateAtProgram (t1Root (dcI t1D)) (t1Legs (dcV t1D))))
    (t1Legs (dcV t1E)) (rotateAtProgram (t1Root (dcI t1E)) (t1Legs (dcV t1E)))

/-- The drawing after the pass of the corner of `d`. -/
def t1M₄P (C : CoreLabels) : Program (T1In G k) Macro (t1InB G k) MB :=
  (passOptJP C 5).comp ((t1M₃P C).fanout ((dcS t1D).fanout ((t1B.fanout (natProgram 0)).fanout
    ((t1Fringe (dcI t1D)).fanout ((linkEndProgram (t1Root (dcI t1D)) (t1Stem (dcI t1D))).fanout
      ((t1HostIn (dcI t1D)).fanout ((t1HostIn (dcI t1E)).fanout ((hostNameProgram (dcN t1D)).fanout
        ((t1Sw 0 0).fanout ((t1Sw 0 1).fanout ((t1Sw 0 2).fanout t1E₀)))))))))))

/-- The drawing after the first half of the preparation of `x`. -/
def t1M₅P (C : CoreLabels) : Program (T1In G k) Macro (t1InB G k) MB :=
  sideAP C (t1M₄P C) (dcS t1D) (t1Root (dcI t1D)) (appP t1OsxProgram (singleProgram (t1Root (dcI t1Bx)))) t1LaProgram t1B (natProgram 1) t1E₀

/-- The stem of the second clearing at `x`. -/
def t1LBxProgram : Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  consP ((t1Sw 2 0).fanout ((t1Sw 2 2).fanout ((t1Root (dcI t1Bx)).fanout (constant _ BB false))))
    (t1Stem (dcI t1Bx))

/-- The drawing after the preparation of `x`. -/
def t1M₆P (C : CoreLabels) : Program (T1In G k) Macro (t1InB G k) MB :=
  sideBXP C (t1M₅P C) (dcS t1D) (linkEndProgram (t1Root (dcI t1D)) t1LaProgram) (t1Sw 2 1) t1RestxProgram t1LBxProgram t1B (natProgram 3) t1E₀

/-- The drawing after the first half of the preparation of `y`. -/
def t1M₇P (C : CoreLabels) : Program (T1In G k) Macro (t1InB G k) MB :=
  sideAP C (t1M₆P C) (dcS t1E) (t1Root (dcI t1E)) (consP (t1Root (dcI t1Ay)) t1OsyProgram) (t1Stem (dcI t1E)) t1B (natProgram 4)
    t1E₀

/-- The stem of the second clearing at `y`. -/
def t1LByProgram : Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  consP ((sweepNameProgram t1B (natProgram 5) (natMulProgram (natProgram 2) (lengthProgram t1OsyProgram))).fanout
    ((sweepNameProgram t1B (natProgram 5) (addP (natMulProgram (natProgram 2) (lengthProgram t1OsyProgram)) (natProgram 2))).fanout
      ((t1Root (dcI t1Ay)).fanout (constant _ BB false)))) (t1Stem (dcI t1Ay))

/-- **The drawing before the sweep** (`ReplayTable.tag1Prepare`). -/
def t1M₈P (C : CoreLabels) : Program (T1In G k) Macro (t1InB G k) MB :=
  sideBYP C (t1M₇P C) (dcS t1E) (linkEndProgram (t1Root (dcI t1E)) (t1Stem (dcI t1E)))
    (sweepNameProgram t1B (natProgram 5) (addP (natMulProgram (natProgram 2) (lengthProgram t1OsyProgram)) (natProgram 1))) t1RestyProgram t1LByProgram t1B (natProgram 6) t1E₀

/-! ## The sweep -/

/-- The endpoint `U` of the sweep, at `y` (`ReplayTable.tag1SideY`). -/
def t1UP : Program (T1In G k) SlideSide (t1InB G k) SideB :=
  mkSideProgram (t1Sw 6 1) (linkEndProgram (t1Root (dcI t1Ay)) (t1Stem (dcI t1Ay)))
    (linkEndProgram (t1Root (dcI t1E)) (t1Stem (dcI t1E))) (t1Sw 6 0) (t1Sw 6 2) (t1Sw 0 4) (hostNameProgram (dcN t1Ay))
    (revProgram (chainNewsProgram (clearChainProgram t1B (natProgram 6) (revProgram t1RestyProgram) (natProgram 2))))

/-- The endpoint `V` of the sweep, at `x` (`ReplayTable.tag1SideX`). -/
def t1VP : Program (T1In G k) SlideSide (t1InB G k) SideB :=
  let r₂ := natMulProgram (natProgram 2) (lengthProgram t1RestxProgram)
  mkSideProgram (sweepNameProgram t1B (natProgram 3) (addP r₂ (natProgram 1))) (linkEndProgram (t1Root (dcI t1Bx)) (t1Stem (dcI t1Bx)))
    (linkEndProgram (t1Root (dcI t1D)) t1LaProgram) (sweepNameProgram t1B (natProgram 3) r₂) (sweepNameProgram t1B (natProgram 3) (addP r₂ (natProgram 2)))
    (t1Sw 0 3) (hostNameProgram (dcN t1Bx)) (revProgram (chainNewsProgram (clearChainProgram t1B (natProgram 3) (revProgram t1RestxProgram) (natProgram 0))))

/-- The interval of the sweep (`ReplayTable.tag1Interval`). -/
def t1FsProgram : Program (T1In G k) (List FringeLeaf) (t1InB G k) fLsB :=
  appP (t1Fringe (dcI t1E)) (shiftPathProgram (t1HostIn (dcI t1D)) (hostNameProgram (dcN t1D))
    (mapWithProgram (t1Fringe (dcI t1D)) (renameLeafProgram (liftRenP (passNameProgram t1B (natProgram 0) (natProgram 5)
      (pathOldProgram (t1Fringe (dcI t1D))))) (entProgram fLB))))

/-- The host ribbon read by `V` at the start of the sweep (`passIn`). -/
def t1VInProgram : Program (T1In G k) ℕ (t1InB G k) NB :=
  ifProgram (isNilProgram (t1Fringe (dcI t1D))) (t1HostIn (dcI t1D)) (hostNameProgram (dcN t1D))

/-- The constants of the sweep: the shore of `e`, the base, the empty word and the host ribbon read at `e`. -/
def t1SwCtxProgram : Program (T1In G k) SweepCtx (t1InB G k) sweepCtxB :=
  (dcS t1E).fanout (t1B.fanout (t1E₀.fanout (t1HostIn (dcI t1E))))

/-- The state of the sweep at its start: the prepared drawing, no events, the step `8`, the interval, the endpoints, the
host ribbon read by `V` and the two COPY nodes of the bare corners. -/
def t1St₀P (C : CoreLabels) : Program (T1In G k) SweepSt (t1InB G k) sweepStB :=
  ((t1M₈P C).fanout (constant _ _ ([], ([], ([], []))))).fanout ((natProgram 8).fanout (t1FsProgram.fanout (t1UP.fanout
    (t1VP.fanout (t1VInProgram.fanout ((copyNodeProgram C (consP (t1HostIn (dcI t1Bx)) (singleProgram (t1Sw 0 3)))).fanout
      (copyNodeProgram C (consP (t1HostIn (dcI t1Ay)) (singleProgram (t1Sw 0 4))))))))))

/-- **The sweep of the move of tag 1**, the bounded fold of its steps, one per leaf of the interval. -/
def t1FoldProgram (C : CoreLabels) : Program (T1In G k) SweepSt (t1InB G k) sweepStB :=
  (sweepFoldProgram C).comp ((t1St₀P C).fanout (mapWithProgram t1FsProgram (inProgram t1SwCtxProgram)))

end Stages

/-! ## The parts of a state of the sweep -/

section Parts

/-- The encoding of the tail of a state of the sweep after its replay state. -/
abbrev sweepTlB : BitEncoding (ℕ × (List FringeLeaf × (SlideSide × (SlideSide × (ℕ × (MacroVertex × MacroVertex)))))) :=
  prodBitEncoding NB (prodBitEncoding fLsB (prodBitEncoding SideB (prodBitEncoding SideB (prodBitEncoding NB
    (prodBitEncoding VB VB)))))

/-- The tail of a state of the sweep after its replay state. -/
def ssTl : Program SweepSt (ℕ × (List FringeLeaf × (SlideSide × (SlideSide × (ℕ × (MacroVertex × MacroVertex))))))
    sweepStB sweepTlB := projectSecond MSB sweepTlB
/-- The drawing of a state of the sweep. -/
def ssM : Program SweepSt Macro sweepStB MB := (projectFirst MB _).comp (projectFirst MSB _)
/-- The events of a state of the sweep. -/
def ssEv : Program SweepSt (List WiringEvent) sweepStB (listBitEncoding wiringEventBits) :=
  (projectFirst _ _).comp ((projectSecond MB _).comp (projectFirst MSB _))
/-- The endpoint `U` of a state of the sweep. -/
def ssU : Program SweepSt SlideSide sweepStB SideB :=
  (projectFirst SideB _).comp ((projectSecond fLsB _).comp ((projectSecond NB _).comp ssTl))
/-- The endpoint `V` of a state of the sweep. -/
def ssV : Program SweepSt SlideSide sweepStB SideB :=
  (projectFirst SideB _).comp ((projectSecond SideB _).comp ((projectSecond fLsB _).comp
    ((projectSecond NB _).comp ssTl)))
/-- The tail of a state of the sweep after `V`. -/
def ssT₅ := (projectSecond SideB _).comp ((projectSecond SideB _).comp ((projectSecond fLsB _).comp
  ((projectSecond NB _).comp ssTl)))
/-- The host ribbon read by `V` in a state of the sweep. -/
def ssVIn : Program SweepSt ℕ sweepStB NB := (projectFirst NB _).comp ssT₅
/-- The first tracked node of a state of the sweep. -/
def ssVx : Program SweepSt MacroVertex sweepStB VB := (projectFirst VB VB).comp ((projectSecond NB _).comp ssT₅)
/-- The second tracked node of a state of the sweep. -/
def ssVy : Program SweepSt MacroVertex sweepStB VB := (projectSecond VB VB).comp ((projectSecond NB _).comp ssT₅)

/-- Running the program `ssM` on `st` returns `st.1.1`. -/
@[simp] theorem ssM_run (st : SweepSt) : ssM.run st = st.1.1 := rfl
/-- Running the program `ssEv` on `st` returns `st.1.2.1`. -/
@[simp] theorem ssEv_run (st : SweepSt) : ssEv.run st = st.1.2.1 := rfl
/-- Running the program `ssU` on `st` returns `st.2.2.2.1`. -/
@[simp] theorem ssU_run (st : SweepSt) : ssU.run st = st.2.2.2.1 := rfl
/-- Running the program `ssV` on `st` returns `st.2.2.2.2.1`. -/
@[simp] theorem ssV_run (st : SweepSt) : ssV.run st = st.2.2.2.2.1 := rfl
/-- Running the program `ssVIn` on `st` returns `st.2.2.2.2.2.1`. -/
@[simp] theorem ssVIn_run (st : SweepSt) : ssVIn.run st = st.2.2.2.2.2.1 := rfl
/-- Running the program `ssVx` on `st` returns `st.2.2.2.2.2.2.1`. -/
@[simp] theorem ssVx_run (st : SweepSt) : ssVx.run st = st.2.2.2.2.2.2.1 := rfl
/-- Running the program `ssVy` on `st` returns `st.2.2.2.2.2.2.2`. -/
@[simp] theorem ssVy_run (st : SweepSt) : ssVy.run st = st.2.2.2.2.2.2.2 := rfl

end Parts

/-! ## The closing, the merges and the events -/

section Close

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (C : CoreLabels)

/-- The step after the sweep. -/
def t1KcProgram : Program (T1In G k) ℕ (t1InB G k) NB := addP (natProgram 8) (natMulProgram (natProgram 2) (lengthProgram t1FsProgram))

/-- The drawing after the sweep, the endpoints and the host ribbon of `V` at its end. -/
def t1M₉P : Program (T1In G k) Macro (t1InB G k) MB := ssM.comp (t1FoldProgram C)
/-- The endpoint `U` at the end of the sweep. -/
def t1U₉P : Program (T1In G k) SlideSide (t1InB G k) SideB := ssU.comp (t1FoldProgram C)
/-- The endpoint `V` at the end of the sweep. -/
def t1V₉P : Program (T1In G k) SlideSide (t1InB G k) SideB := ssV.comp (t1FoldProgram C)

/-- The ports of a tracked node at the end of the sweep. -/
def t1PortsProgram (v : Program SweepSt MacroVertex sweepStB VB) :
    Program (T1In G k) (List (ℕ × Bool)) (t1InB G k) (listBitEncoding PortB) :=
  (projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp (v.comp (t1FoldProgram C))

/-- The host ribbon read by the COPY node of `bx` at the end of the sweep. -/
def t1HxProgram : Program (T1In G k) ℕ (t1InB G k) NB :=
  (projectFirst NB BB).comp (getDP (natProgram 0) (t1PortsProgram C ssVx) (0, false))
/-- The host ribbon read by the COPY node of `ay` at the end of the sweep. -/
def t1HyProgram : Program (T1In G k) ℕ (t1InB G k) NB :=
  (projectFirst NB BB).comp (getDP (natProgram 0) (t1PortsProgram C ssVy) (0, false))
/-- The second leg of the COPY node of `ay` at the end of the sweep. -/
def t1Hy'P : Program (T1In G k) ℕ (t1InB G k) NB :=
  (projectFirst NB BB).comp (getDP (natProgram 1) (t1PortsProgram C ssVy) (0, false))

/-- **The drawing of the move of tag 1** (`ReplayTable.tag1Write`): the face closed after the sweep and the two
two-leg COPY nodes merged. -/
def t1WriteProgram : Program (T1In G k) Macro (t1InB G k) MB :=
  let m₁₀ := closeFaceProgram C (t1M₉P C) (dcS t1E) (t1U₉P C) (t1V₉P C) (t1HostIn (dcI t1E)) (ssVIn.comp (t1FoldProgram C)) t1B
    t1KcProgram t1E₀
  let m₁₁ := mergeRegionProgram.comp (m₁₀.fanout ((singleProgram (copyNodeProgram C (consP (t1HxProgram C) (singleProgram (t1Sw 0 3))))).fanout
    ((constant _ _ []).fanout (singleProgram ((t1HxProgram C).fanout (t1Sw 0 3))))))
  mergeRegionProgram.comp (m₁₁.fanout ((singleProgram (copyNodeProgram C (consP (t1HyProgram C) (singleProgram (t1Hy'P C))))).fanout
    ((constant _ _ []).fanout (singleProgram ((t1HyProgram C).fanout (t1Hy'P C))))))

/-- The events of the pass of the corner of `d`. -/
def t1Ev₀P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  ifProgram (isNilProgram (t1Fringe (dcI t1D))) (constant _ _ [])
    (passEventsProgram (evCtxProgram (t1M₃P C) t1B (natProgram 1) (natProgram 3)) (passNameProgram t1B (natProgram 0) (natProgram 5)
      (pathOldProgram (t1Fringe (dcI t1D)))) (t1Fringe (dcI t1D)) (t1Sw 0 1) (t1Sw 0 2))

/-- The events of the first clearing at `x`. -/
def t1Ev₁P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  let os := appP t1OsxProgram (singleProgram (t1Root (dcI t1Bx)))
  clearStepEventsRevProgram (insertStripPC C (t1M₄P C) (dcS t1D) (t1Root (dcI t1D)) (t1Sw 1 0) (t1Sw 1 1) (t1Sw 1 2) t1E₀
    os) t1B (natProgram 2) os (consP ((t1Sw 1 1).fanout ((t1Sw 1 2).fanout ((t1Root (dcI t1D)).fanout
      (constant _ BB false)))) t1LaProgram)

/-- The events of the second clearing at `x`. -/
def t1Ev₂P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  clearStepEventsRevProgram (t1M₅P C) t1B (natProgram 3) (consP (linkEndProgram (t1Root (dcI t1D)) t1LaProgram) t1RestxProgram) t1LBxProgram

/-- The events of the first clearing at `y`. -/
def t1Ev₃P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  let os := consP (t1Root (dcI t1Ay)) t1OsyProgram
  clearStepEventsRevProgram (insertStripPC C (t1M₆P C) (dcS t1E) (t1Root (dcI t1E)) (t1Sw 4 0) (t1Sw 4 1) (t1Sw 4 2) t1E₀
    os) t1B (natProgram 5) os (consP ((t1Sw 4 1).fanout ((t1Sw 4 2).fanout ((t1Root (dcI t1E)).fanout
      (constant _ BB false)))) (t1Stem (dcI t1E)))

/-- The events of the second clearing at `y`. -/
def t1Ev₄P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  clearStepEventsRevProgram (t1M₇P C) t1B (natProgram 6) (appP t1RestyProgram (singleProgram (linkEndProgram (t1Root (dcI t1E)) (t1Stem (dcI t1E)))))
    t1LByProgram

/-- The strip of an endpoint as a link. -/
def t1LinkOf (U : Program (T1In G k) SlideSide (t1InB G k) SideB) :
    Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  singleProgram ((sdY1Program U).fanout ((sdY2Program U).fanout ((sdLP U).fanout (constant _ BB false))))

/-- The events of the clearing of the stem of `V` after the sweep. -/
def t1Ev₆P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  clearStepEventsProgram (t1M₉P C) t1B t1KcProgram (appP (sdOthersProgram (t1V₉P C)) (singleProgram (sdRP (t1V₉P C)))) (t1LinkOf (t1V₉P C))

/-- The drawing after the clearing of the stem of `V`. -/
def t1M₉'P : Program (T1In G k) Macro (t1InB G k) MB :=
  let ts := clearChainProgram t1B t1KcProgram (appP (sdOthersProgram (t1V₉P C)) (singleProgram (sdRP (t1V₉P C)))) (natProgram 0)
  clearOptPC C (t1M₉P C) (notP (dcS t1E)) (sdNP (t1V₉P C)) (t1LinkOf (t1V₉P C)) ts (sweepNameProgram t1B t1KcProgram (natProgram 0))
    (chainOutProgram (sweepNameProgram t1B t1KcProgram (natProgram 0)) ts) t1E₀

/-- The events of the clearing of the stem of `U` after the sweep. -/
def t1Ev₇P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  clearStepEventsProgram (t1M₉'P C) t1B (addP t1KcProgram (natProgram 1)) (consP (sdRP (t1U₉P C)) (sdOthersProgram (t1U₉P C)))
    (t1LinkOf (t1U₉P C))

/-- **The events of the move of tag 1** (`ReplayTable.tag1Events`). -/
def t1EventsProgram : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  appP (appP (appP (appP (appP (appP (appP (t1Ev₀P C) (t1Ev₁P C)) (t1Ev₂P C)) (t1Ev₃P C)) (t1Ev₄P C))
    (ssEv.comp (t1FoldProgram C))) (t1Ev₆P C)) (t1Ev₇P C)

/-- **The move of tag 1 on a black bigon as one program**: the state after the move and the ledger times the
inverse of the ledger of `q`. -/
def tag1Program (lt : ScaleLedgers G k) : Program (T1In G k) (MacroState × ScalarLedger G k) (t1InB G k)
    (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  (afterMoveProgram t1S (t1WriteProgram C) (t1EventsProgram C)).fanout (ledMulProgram t1Led (ledInvProgram (constant _ _ lt.q)))

end Close

section Runs

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (d : ℕ) (s : MacroState)
  (led : ScalarLedger G k) (t : DataTab)

/-- Running the program `t1OsxProgram` on `((s, led), (t, t1Ctx M d))` returns `ReplayTable.tag1OthersX M
(tabLegs t) (tabRoot t) d`. -/
theorem t1OsxProgram_run : t1OsxProgram.run ((s, led), (t, t1Ctx M d)) = ReplayTable.tag1OthersX M (tabLegs t) (tabRoot t) d := by
  simp only [t1OsxProgram, takeP_run, subP_run, lengthProgram_run, dropP_run, natProgram_run, rotateAtProgram_run, t1Root_run, t1Legs_run,
    dcI_run, dcV_run, t1D_run, ReplayTable.tag1OthersX, List.drop_one, ← List.dropLast_eq_take]
  rfl

/-- Running the program `t1OsyProgram` on `((s, led), (t, t1Ctx M d))` returns `ReplayTable.tag1OthersY M
(tabLegs t) (tabRoot t) d`. -/
theorem t1OsyProgram_run : t1OsyProgram.run ((s, led), (t, t1Ctx M d)) = ReplayTable.tag1OthersY M (tabLegs t) (tabRoot t) d := by
  simp only [t1OsyProgram, dropP_run, natProgram_run, rotateAtProgram_run, t1Root_run, t1Legs_run, dcI_run, dcV_run, t1E_run,
    ReplayTable.tag1OthersY]
  rfl

/-- Running the program `t1M₈P (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag1Prepare` given in the statement. -/
theorem t1M₈P_run : (t1M₈P (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag1Prepare M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  have hx := t1OsxProgram_run M d s led t
  have hy := t1OsyProgram_run M d s led t
  simp only [t1M₈P, t1M₇P, t1M₆P, t1M₅P, t1M₄P, t1M₃P, sideBYP_run, sideAP_run, sideBXP_run, Program.comp_run,
    Program.fanout_run, passOptJP_run, permCopyPC_run, insertHostCopyProgram_run, extendEmptyProgram_run, t1M_run, appP_run,
    singleProgram_run, consP_run, t1LaProgram, t1LBxProgram, t1LByProgram, t1RestxProgram, t1RestyProgram, ifProgram_run, isNilProgram_run, revProgram_run, chainNewsProgram_run,
    clearChainProgram_run, linkEndProgram_run, sweepNameProgram_run, natMulProgram_run, addP_run, lengthProgram_run, natProgram_run, constant_run,
    rotateAtProgram_run, legNameProgram_run, hostNameProgram_run, t1Sw_run, t1B_run, t1E₀_run, t1HostIn_run, t1Root_run, t1Stem_run,
    t1Fringe_run, t1Legs_run, dcI_run, dcS_run, dcN_run, dcV_run, t1D_run, t1E_run, t1Bx_run, t1Ay_run, hx, hy,
    decide_eq_true_eq]
  unfold ReplayTable.tag1Prepare
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks]
  rfl

/-- Running the program `t1UP` on `((s, led), (t, t1Ctx M d))` returns `ReplayTable.tag1SideY M
(tabLegs t) (tabRoot t) (tabStem t) d s.freshBase`. -/
theorem t1UP_run : t1UP.run ((s, led), (t, t1Ctx M d)) =
    ReplayTable.tag1SideY M (tabLegs t) (tabRoot t) (tabStem t) d s.freshBase := by
  have hy := t1OsyProgram_run M d s led t
  simp only [t1UP, mkSideProgram_run, t1RestyProgram, revProgram_run, chainNewsProgram_run, clearChainProgram_run, linkEndProgram_run, t1Sw_run, t1B_run,
    natProgram_run, hostNameProgram_run, t1Root_run, t1Stem_run, dcI_run, dcN_run, t1E_run, t1Ay_run, hy]
  rfl

/-- Running the program `t1VP` on `((s, led), (t, t1Ctx M d))` returns the value of
`ReplayTable.tag1SideX` given in the statement. -/
theorem t1VP_run : t1VP.run ((s, led), (t, t1Ctx M d)) =
    ReplayTable.tag1SideX M (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase := by
  have hx := t1OsxProgram_run M d s led t
  simp only [t1VP, mkSideProgram_run, t1RestxProgram, t1LaProgram, revProgram_run, chainNewsProgram_run, clearChainProgram_run, linkEndProgram_run, t1Sw_run,
    t1B_run, natProgram_run, hostNameProgram_run, sweepNameProgram_run, addP_run, natMulProgram_run, lengthProgram_run, t1Root_run, t1Stem_run,
    t1Fringe_run, dcI_run, dcN_run, t1D_run, t1Bx_run, ifProgram_run, isNilProgram_run, appP_run, singleProgram_run, Program.fanout_run,
    constant_run, hx, decide_eq_true_eq]
  unfold ReplayTable.tag1SideX
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks]
  rfl

/-- Running the program `t1FsProgram` on `((s, led), (t, t1Ctx M d))` returns `ReplayTable.tag1Interval M
(tabHostIn t) (tabFringe t) d s.freshBase`. -/
theorem t1FsProgram_run : t1FsProgram.run ((s, led), (t, t1Ctx M d)) =
    ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d s.freshBase := by
  simp only [t1FsProgram, appP_run, shiftPathProgram_run, mapWithProgram_run, renameLeafProgram_run, liftRenP_run, passNameProgram_run, entProgram_run,
    pathOldProgram_run, t1Fringe_run, t1HostIn_run, hostNameProgram_run, t1B_run, natProgram_run, dcI_run, dcN_run, t1D_run, t1E_run]
  rfl

/-- Running the program `t1VInProgram` on `((s, led), (t, t1Ctx M d))` returns `ReplayTable.passIn
(tabFringe t d) (tabHostIn t d) (hostName (M.name d))`. -/
theorem t1VInProgram_run : t1VInProgram.run ((s, led), (t, t1Ctx M d)) =
    ReplayTable.passIn (tabFringe t d) (tabHostIn t d) (hostName (M.name d)) := by
  simp only [t1VInProgram, ifProgram_run, isNilProgram_run, t1Fringe_run, t1HostIn_run, hostNameProgram_run, dcI_run, dcN_run, t1D_run,
    decide_eq_true_eq, ReplayTable.passIn]
  rfl

/-- **The fold of the move of tag 1 computes the sweep**: its drawing, its events, its endpoints and the two COPY nodes
of the bare corners renamed. -/
theorem t1FoldProgram_parts :
    let b := s.freshBase
    let e := M.face d
    let fs := ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d b
    let U := ReplayTable.tag1SideY M (tabLegs t) (tabRoot t) (tabStem t) d b
    let V := ReplayTable.tag1SideX M (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d b
    let vIn := ReplayTable.passIn (tabFringe t d) (tabHostIn t d) (hostName (M.name d))
    let m₈ := T.tag1Prepare M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d b s.1
    let st' := (t1FoldProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d))
    st'.1.1 = T.sweep (M.shore e) b s.1.1.length fs.length 8 fs m₈ U V (tabHostIn t e) vIn ∧
      st'.1.2.1 = T.sweepEvents (M.shore e) b s.1.1.length fs.length 8 fs m₈ U V (tabHostIn t e) vIn ∧
      (st'.2.2.2.1, st'.2.2.2.2.1, st'.2.2.2.2.2.1) =
        sweepEnd (M.shore e) b fs.length 8 fs U V (hostName (M.name e)) vIn ∧
      st'.2.2.2.2.2.2.1 = sweepTrack (M.shore e) b fs.length 8 fs U V
        (copyNode T.L [tabHostIn t (M.rotBefore (M.pair e)), sweepName b 0 3]) ∧
      st'.2.2.2.2.2.2.2 = sweepTrack (M.shore e) b fs.length 8 fs U V
        (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4]) := by
  intro b e fs U V vIn m₈ st'
  have hst : st' = (List.replicate fs.length (M.shore e, (b, (s.1.1.length, tabHostIn t e)))).foldl
      (fun st c => T.sweepStep c st) ((m₈, ([], ([], ([], [])))), (8, (fs, (U, (V, (vIn,
        (copyNode T.L [tabHostIn t (M.rotBefore (M.pair e)), sweepName b 0 3],
          copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4]))))))) := by
    simp only [st', t1FoldProgram, Program.comp_run, Program.fanout_run, mapWithProgram_run, inProgram_run, List.map_const',
      t1St₀P, t1SwCtxProgram, constant_run, natProgram_run, copyNodeProgram_run, consP_run, singleProgram_run, t1HostIn_run, t1Sw_run,
      t1B_run, t1E₀_run, dcI_run, dcS_run, t1E_run, t1Bx_run, t1Ay_run, t1M₈P_run, t1FsProgram_run, t1UP_run, t1VP_run,
      t1VInProgram_run, sweepFoldProgram_run]
    rfl
  rw [hst]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := T.sweepStep_foldl (M.shore e, (b, (s.1.1.length, tabHostIn t e))) fs.length m₈ []
    ([], ([], [])) 8 fs U V (hostName (M.name e)) vIn (copyNode T.L [tabHostIn t (M.rotBefore (M.pair e)),
      sweepName b 0 3]) (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4])
  exact ⟨h₁, h₂.trans (List.nil_append _), h₃, h₄, h₅⟩

/-- Running the program `t1WriteProgram (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag1Write` given in the statement. -/
theorem t1WriteProgram_run : (t1WriteProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag1Write M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, -, h₃, h₄, h₅⟩ := t1FoldProgram_parts T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  have hW := congrArg (fun p => p.2.2) h₃
  dsimp only at hU hV hW
  simp only [t1WriteProgram, Program.comp_run, Program.fanout_run, mergeRegionProgram_run, closeFaceProgram_run, t1M₉P, t1U₉P, t1V₉P,
    ssM_run, ssU_run, ssV_run, ssVIn_run, t1HxProgram, t1HyProgram, t1Hy'P, t1PortsProgram, ssVx_run, ssVy_run, projectFirst_run,
    projectSecond_run, getDP_run, natProgram_run, copyNodeProgram_run, consP_run, singleProgram_run, constant_run, dcS_run, t1E_run,
    t1HostIn_run, dcI_run, t1B_run, t1KcProgram, addP_run, natMulProgram_run, lengthProgram_run, t1FsProgram_run, t1E₀_run, t1Sw_run, h₁,
    h₄, h₅, hU, hV, hW]
  unfold ReplayTable.tag1Write
  simp only [drop_one_headD]
  simp only [t1Ctx, dartCtx, headD_eq_getD]

/-- Running the program `t1EventsProgram (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag1Events` given in the statement. -/
theorem t1EventsProgram_run : (t1EventsProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag1Events M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := t1FoldProgram_parts T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  dsimp only at hU hV
  have hx := t1OsxProgram_run M d s led t
  have hy := t1OsyProgram_run M d s led t
  simp only [t1EventsProgram, appP_run, Program.comp_run, Program.fanout_run, ssEv_run, h₂, t1Ev₀P, t1Ev₁P, t1Ev₂P, t1Ev₃P,
    t1Ev₄P, t1Ev₆P, t1Ev₇P, t1M₉'P, t1M₉P, t1U₉P, t1V₉P, t1LinkOf, ssM_run, ssU_run, ssV_run, h₁, hU, hV,
    clearStepEventsRevProgram_run, clearStepEventsProgram_run, insertStripPC_run, passEventsProgram_run, evCtxProgram_run, evCtx_len,
    evCtx_tmp, clearOptPC_run, sdNP_run, sdRP_run, sdLP_run, sdY1Program_run, sdY2Program_run, sdOthersProgram_run, notP_run,
    t1M₇P, t1M₆P, t1M₅P, t1M₄P, t1M₃P, sideAP_run, sideBXP_run, passOptJP_run, permCopyPC_run,
    insertHostCopyProgram_run, extendEmptyProgram_run, t1M_run, singleProgram_run, consP_run, t1LaProgram, t1LBxProgram, t1LByProgram, t1RestxProgram,
    t1RestyProgram, ifProgram_run, isNilProgram_run, revProgram_run, chainNewsProgram_run, clearChainProgram_run, chainOutProgram_run, linkEndProgram_run,
    sweepNameProgram_run, natMulProgram_run, addP_run, lengthProgram_run, natProgram_run, constant_run, rotateAtProgram_run, legNameProgram_run,
    hostNameProgram_run, passNameProgram_run, pathOldProgram_run, t1KcProgram, t1FsProgram_run, t1Sw_run, t1B_run, t1E₀_run, t1HostIn_run,
    t1Root_run, t1Stem_run, t1Fringe_run, t1Legs_run, dcI_run, dcS_run, dcN_run, dcV_run, t1D_run, t1E_run, t1Bx_run,
    t1Ay_run, hx, hy, decide_eq_true_eq]
  unfold ReplayTable.tag1Events
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks]
  rfl

/-- **The program of the move of tag 1 computes it**: on a state with a ledger, a table and the darts of the black
bigon `d`, the state after the move with the drawing data of the table and the ledger times the inverse of the ledger
of `q`. -/
theorem tag1Program_run (lt : ScaleLedgers G k) : (tag1Program (ofTable T) lt).run ((s, led), (t, t1Ctx M d)) =
    (T.tag1State M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s, led * lt.q⁻¹) := by
  simp only [tag1Program, Program.fanout_run, afterMoveProgram_run, t1WriteProgram_run, t1EventsProgram_run, ledMulProgram_run, ledInvProgram_run,
    constant_run, t1S_run, t1Led_run]
  rfl

end Runs

/-! ## The move at a state and a row -/

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The darts of the move of tag 1, read at the row** (`t1Ctx` of the live map read at the row). -/
def t1CtxProgram (C : CoreLabels) : Program (CoreI G k) T1Ctx (coreIB G k) t1CB :=
  let e := dFaceProgram cRot cPair cDart
  (cDartCtxProgram C cDart).fanout ((cDartCtxProgram C e).fanout ((cDartCtxProgram C (cRotBeforeProgram (getDP e cPair 0))).fanout
    (cDartCtxProgram C (getDP (getDP e cRot 0) cRot 0))))

/-- Running the program `t1CtxProgram C` on `(s, step)` returns `t1Ctx (readMap C s.1.1.2.2 step)
(stepDart step)`. -/
theorem t1CtxProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (t1CtxProgram C).run (s, step) = t1Ctx (readMap C s.1.1.2.2 step) (stepDart step) := by
  have he : (dFaceProgram cRot cPair cDart).run (s, step) = (readMap C s.1.1.2.2 step).face (stepDart step) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cDart_run, LiveMap.face]
    rfl
  have hb : (cRotBeforeProgram (getDP (dFaceProgram cRot cPair cDart) cPair 0)).run (s, step) =
      (readMap C s.1.1.2.2 step).rotBefore ((readMap C s.1.1.2.2 step).pair
        ((readMap C s.1.1.2.2 step).face (stepDart step))) := by
    rw [rotBefore_readMap]
    simp only [cRotBeforeProgram, ifProgram_run, memP_run, idxOfProgram_run, natProgram_run, getDP_run, cRot_run, cPair_run, he,
      decide_eq_true_eq]
    rfl
  have ha : (getDP (getDP (dFaceProgram cRot cPair cDart) cRot 0) cRot 0).run (s, step) =
      (readMap C s.1.1.2.2 step).rot ((readMap C s.1.1.2.2 step).rot ((readMap C s.1.1.2.2 step).face
        (stepDart step))) := by
    simp only [getDP_run, cRot_run, he]
    rfl
  simp only [t1CtxProgram, Program.fanout_run, cDartCtxProgram_run C, cDart_run, he, hb, ha, t1Ctx]

variable {K : Type} [Field K] [StarRing K]

/-- **The move of tag 1 at a state and a row, as one program** (`tag1Core`): the program of the move on the state, the
table read off the drawing and the row, and the darts of the move read at the row. -/
def tag1CP (C : CoreLabels) (lt : ScaleLedgers G k) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  (tag1Program C lt).comp (cState.fanout ((readDataTabProgram C).fanout (t1CtxProgram C)))

/-- **The program of the move of tag 1 at a state and a row is the move** (`tag1Core`). -/
theorem tag1CP_run (T : ReplayTable K) (lt : ScaleLedgers G k) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) : (tag1CP (ofTable T) lt).run (s, step) = tag1Core T lt s step := by
  simp only [tag1CP, Program.comp_run, Program.fanout_run, readDataTabProgram_run, t1CtxProgram_run, cState, projectFirst_run]
  rw [tag1Program_run]
  rfl

end Core

end SymPlGH.Record.Direct.CoreProg
