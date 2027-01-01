module

public import SymPlGH.Even.Direct.Core.CoreTag2Prog

/-!
# The move of tag 2 at a dart of a row as one program

Lemmas 14.9, 14.11 and 14.34. The darts the move of tag 1
or 2 reads can be read at any dart of the live map at a row, given by a program (`t1CtxAtProgram`, `t1CtxAtProgram_run`); at the
dart of the row they are those of `t1CtxProgram` (`t1CtxP_eq_at`). So the black leaf petal at a dart of a row is one program
(`tag2CPAt`, `tag2CPAt_run`), and the move of tag 2 at a row is that program at the dart of the row (`tag2CP_eq_at`).
The terminal white petal reads the black leaf petal at the dart after its dart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The darts the moves of tags 1 and 2 read at a dart, read at the row** (`t1Ctx` of the live map read at the row,
at the dart the program `x` gives). -/
def t1CtxAtProgram (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) :
    Program (CoreI G k) T1Ctx (coreIB G k) t1CB :=
  let e := dFaceProgram cRot cPair x
  (cDartCtxProgram C x).fanout ((cDartCtxProgram C e).fanout ((cDartCtxProgram C (cRotBeforeProgram (getDP e cPair 0))).fanout
    (cDartCtxProgram C (getDP (getDP e cRot 0) cRot 0))))

/-- Running the program `t1CtxAtProgram C x` on `(s, step)` returns `t1Ctx (readMap C s.1.1.2.2 step)
(x.run (s, step))`. -/
theorem t1CtxAtProgram_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    (t1CtxAtProgram C x).run (s, step) = t1Ctx (readMap C s.1.1.2.2 step) (x.run (s, step)) := by
  have he : (dFaceProgram cRot cPair x).run (s, step) = (readMap C s.1.1.2.2 step).face (x.run (s, step)) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, LiveMap.face]
    rfl
  have hb : (cRotBeforeProgram (getDP (dFaceProgram cRot cPair x) cPair 0)).run (s, step) =
      (readMap C s.1.1.2.2 step).rotBefore ((readMap C s.1.1.2.2 step).pair
        ((readMap C s.1.1.2.2 step).face (x.run (s, step)))) := by
    rw [rotBefore_readMap]
    simp only [cRotBeforeProgram, ifProgram_run, memP_run, idxOfProgram_run, natProgram_run, getDP_run, cRot_run, cPair_run, he,
      decide_eq_true_eq]
    rfl
  have ha : (getDP (getDP (dFaceProgram cRot cPair x) cRot 0) cRot 0).run (s, step) =
      (readMap C s.1.1.2.2 step).rot ((readMap C s.1.1.2.2 step).rot ((readMap C s.1.1.2.2 step).face
        (x.run (s, step)))) := by
    simp only [getDP_run, cRot_run, he]
    rfl
  simp only [t1CtxAtProgram, Program.fanout_run, cDartCtxProgram_run C, he, hb, ha, t1Ctx]

variable {K : Type} [Field K] [StarRing K]

/-- **The black leaf petal at a dart of a row, as one program**: the program of the move on the state, the table read
off the drawing and the row, and the darts of the move read at the dart the program `x` gives. -/
def tag2CPAt (C : CoreLabels) (lt : ScaleLedgers G k) (x : Program (CoreI G k) ℕ (coreIB G k) NB) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  (tag2Program C lt).comp (cState.fanout ((readDataTabProgram C).fanout (t1CtxAtProgram C x)))

/-- **The program of the black leaf petal at a dart of a row is the move at that dart**: the state after the move with
the drawing data of the table read at the row, and the ledger times `q` to the power of the exponent of the move. -/
theorem tag2CPAt_run (T : ReplayTable K) (lt : ScaleLedgers G k) (x : Program (CoreI G k) ℕ (coreIB G k) NB)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (tag2CPAt (ofTable T) lt x).run (s, step) =
      (T.tag2State (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
        (x.run (s, step)) s.1,
      s.2 * lt.q ^ tag2Exp (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step)) (x.run (s, step)) s.1.freshBase) := by
  simp only [tag2CPAt, Program.comp_run, Program.fanout_run, readDataTabProgram_run, t1CtxAtProgram_run, cState, projectFirst_run]
  rw [tag2Program_run]

end Core

end SymPlGH.Record.Direct.CoreProg
