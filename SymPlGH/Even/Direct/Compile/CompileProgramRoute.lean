module

public import SymPlGH.Even.Direct.Compile.CompileProgramCutsFold
public import SymPlGH.Even.Direct.Compile.CompileProgramDrawing
public import SymPlGH.Even.Direct.Even.EvenRouteAssembly
public import SymPlGH.Even.Direct.LabelStartsProgram

/-!
# The program of the terminal compilation over the even datum of the route

See Lemmas 14.23 and 14.34. The data of the
compilation of the route are programs (`routeReplayPrograms`): the word program of the drawing with one empty node
(`drawingProgProgram`), the ribbon table capped at the empty node (`drawingAddrProgram`), the length of the word program
of the drawing as the bound of the recipe addresses (a recipe address `w` is read at `min w |p.1.1|`, `drawingRa`), the
representative starts (`labelStartsProgram`), the cuts at them (`cutsProgram`) and the datum letter of a letter
(`nameLetterProgram`: the name of the letter among the names of the datum, in its orientation). Given the node tables as
programs, the run of the program of the compilation (`routeCompileProgram`) is the compressed expression of the state,
and the compiled expression of the route is its closed expansion (`routeTerminal_eq`). The word program it is expanded
over has at most `20 (N + 1)²` nodes for a state of `N` bits (`length_compressWords_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The datum letter of a letter as a number: twice the position of its name among `names` (`0` when
absent) plus its orientation. -/
def nameLetterNat (names : List ℕ) (x : ℕ × Bool) : ℕ :=
  2 * (if names.idxOf x.1 < names.length then names.idxOf x.1 else 0) + (if x.2 then 1 else 0)

/-- **The datum letter of a letter** (Lemma 14.34) as a program over a fixed list of names. -/
def nameLetterProgram (names : List ℕ) : Program (ℕ × Bool) ℕ PB NB :=
  let I := PB
  let idx : Program _ ℕ I NB := (firstIndexFramedList NB).comp ((projectFirst NB BB).fanout (constant I LNB names))
  let pos : Program _ ℕ I NB := ifProgram (lessThan.comp (idx.fanout (constant I NB names.length))) idx (constant I NB 0)
  let o : Program _ ℕ I NB := ifProgram (projectSecond NB BB) (constant I NB 1) (constant I NB 0)
  add.comp ((add.comp (pos.fanout pos)).fanout o)

/-- Running the program `nameLetterProgram names` on `x` returns `nameLetterNat names x`. -/
theorem nameLetterProgram_run (names : List ℕ) (x : ℕ × Bool) :
    (nameLetterProgram names).run x = nameLetterNat names x := by
  obtain ⟨a,o⟩ := x
  simp only [nameLetterProgram, nameLetterNat, Program.comp_run, Program.fanout_run, add_run, ifProgram_run,
    lessThan_run, firstIndexFramedList_run, projectFirst_run, projectSecond_run, constant_run]
  by_cases h : names.idxOf a < names.length <;> cases o <;>
    simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> ring

/-- The bound of the recipe addresses: the length of the word program of the drawing. -/
def drawingRaBoundProgram : Program MacroState ℕ macroStateBits NB :=
  (lengthFramedList wordNodeBits).comp ((projectFirst _ _).comp (projectFirst _ _))

/-- Running the program `drawingRaBoundProgram` on `p` returns `p.1.1.length`. -/
theorem drawingRaBoundProgram_run (p : MacroState) : drawingRaBoundProgram.run p = p.1.1.length := by
  simp [drawingRaBoundProgram, projectFirst_run]

end SymPlGH.Record.Direct.CompileProg

namespace SymPlGH.Record.Direct.EvenDatumCore

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation}

/-- The datum letter of a letter is `nameLetterNat`. -/
theorem lo_val (x : ℕ × Bool) : (C.lo x).val = nameLetterNat names x := by
  simp only [EvenDatumCore.lo, nameLetter, EvenDatumCore.nameIdx, nameLetterNat]
  by_cases h : names.idxOf x.1 < names.length <;> simp [h]

/-- **The data of the compilation of the route as programs** (Lemmas 14.23 and 14.34). -/
def routeReplayPrograms (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))) :
    ReplayPrograms (C.routeExpansion f conj rail table) drawingProg drawingAddr drawingRa where
  prog := drawingProgProgram
  prog_run _ := rfl
  addr := drawingAddrProgram
  addr_run p := funext fun r => by rw [drawingAddrProgram_run, tableAddr_drawingAddrTable]; rfl
  raBound := drawingRaBoundProgram
  ra_run p w := by rw [drawingRaBoundProgram_run]; rfl
  starts := labelStartsProgram
  starts_run := labelStartsProgram_run
  cuts := cutsProgram
  cuts_run := cutsProgram_run
  letter := nameLetterProgram names
  letter_run x := by rw [nameLetterProgram_run]; exact (C.lo_val x).symm

end SymPlGH.Record.Direct.EvenDatumCore

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Record.Direct

end SymPlGH.Record.Direct.CompileProg
