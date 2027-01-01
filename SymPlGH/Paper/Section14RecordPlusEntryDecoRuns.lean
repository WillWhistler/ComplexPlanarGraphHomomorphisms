module

public import SymPlGH.Paper.Section14RecordPlusEntryDeco
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch

/-!
# The decorated program of the expansion of a closed record, labelled by the starts of the runs

The letter `k` of the spelling of the node `i` of the program of a record carries the label `(v, 0)` of the variable
`v` of the reader at the start of the ribbon of its letter node (`Record.spellNode`, `Record.startSeed`,
`Record.startLabel`; `Record.plusLab`); so the reading of the decorations at a tuple `y` gives it the slot that `y`
names at that reader (`plusLab_start`).
`Record.plusDecoProgram` is
the decorated program of the expansion of `r` with these labels; without its labels and decorations it is the program of
the expansion (`eraseDecorated_recordPlusDeco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)

/-- **The letter node of the letter `k` of the node `i`** in the flattened program: in the spelling of a letter node
`i` (string `w`), the letter node of its letter `|w| - 1 - k`. -/
def Record.spellNode (r : Record) (i k : ℕ) : ℕ :=
  match r.program.getD i .empty with
  | .letter c o => 1 + blocksLen wl (r.program.take i) + 3 * ((flatLetter wl (c, o)).length - 1 - k) + 1
  | _ => 0

/-- **The labels of the letters of the spellings**: the letter `k` of the node `i` carries the label of the start of
the ribbon of its letter node, the variable of a reader. -/
def Record.plusLab (r : Record) (i k : ℕ) : ℕ × ℕ :=
  (Record.startLabel Cat K r ((Record.startSeed Cat K r (Record.spellNode wl r i k)).getD (0, 0)), 0)

/-- **The decorated program of the expansion of a closed record**, labelled by the starts of the runs. -/
def Record.plusDecoProgram (r : Record) : DecoProgram :=
  SymPlGH.Paper.Section14Record.plusDeco Cat wl (Record.plusLab Cat wl K r) r.program

theorem eraseDecorated_recordPlusDeco (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    eraseDecorated (Record.plusDecoProgram Cat wl K r) = Cat.plusProgram r.program :=
  eraseDecorated_plusDeco Cat wl _ r.program hflat

/-- **The start of the label of a letter of a spelling** at a tuple: the slot that the tuple names at the variable of
the reader at the start of the run of the letter. -/
theorem plusLab_start {d : ℕ} (lo : Letter → Fin P.R.letters) (slot0 : (a : Fin P.R.letters) → Fin (P.R.readerCount a))
    (N : ℕ) (y : List (Fin d)) (vals : ℕ → P.R.Perms) (r : Record) (i k : ℕ)
    (hv : (Record.plusLab Cat wl K r i k).1 < N) (a : Fin P.R.letters) :
    (plusReading lo slot0 N y vals).start (Record.plusLab Cat wl K r i k) a =
      SymPlGH.Evaluation.Odd.Record.EvenProg.startSlot slot0 y[(Record.plusLab Cat wl K r i k).1]? a :=
  plusReading_start lo slot0 N y vals _ hv a

open Classical in
/-- **The variable of the start of the run of a letter** `x` of the expansion: the variable, in
`Record.plusWith Cat (Record.runStarts Cat K r) K r`, of the reader on its run (`0` where there is none). It labels the
letters of the leaf ports of the expansion, which are not read along the program. -/
def Record.letterVar (r : Record) (x : ℕ × ℕ) : ℕ :=
  if h : ∃ y, Record.ReaderD Cat K r y ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y then
    varIndex (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Classical.choose h).1 + (Classical.choose h).2
  else 0

/-- **The variable of the start of the run of a letter** (with (R1)): for a letter on a run with an auxiliary end,
`Record.letterVar` is the variable of the one reader of the run. -/
theorem letterVar_spec (r : Record) (hA : Record.RunsArcs Cat K r) {x : ℕ × ℕ}
    (hx : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) :
    ∃ y, Record.ReaderD Cat K r y ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y ∧
      Record.letterVar Cat K r x = varIndex (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 y.1 + y.2 := by
  obtain ⟨y₀, ⟨hy₀, hl₀⟩, huniq⟩ := runs_R1 Cat K r hA hx haux
  have h : ∃ y, Record.ReaderD Cat K r y ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y :=
    ⟨y₀, hy₀, hl₀⟩
  refine ⟨y₀, hy₀, hl₀, ?_⟩
  unfold Record.letterVar
  rw [dif_pos h, huniq _ (Classical.choose_spec h)]

end SymPlGH.Paper.Section14Record
