module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoRuns
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The decorated program and the oracle table of the expansion of a closed record (Section 14.10, Lemma 14.47)

The walk on the expansion `D⁺ = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2` reads the decorated program
`Record.plusP0`: the decorated program of the expansion labelled by the starts of the runs
(`Record.plusDecoProgram`), followed by a leaf of its own for every word node, labelled by the start of the run of its
first letter (`Record.letterVar`). Its oracle table is `Record.plusTurns` (`turnsOf`).

* `expandVars_plusP0`: the expansion `D⁺` read over the program of the words of `Record.plusP0` is the expansion `D⁺`
  (the field `hexp` of the entry at a tuple), for a well-typed record whose letters are covered and a catalogue whose
  program of the strings is that of the decorated program of the strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)

/-- **The labels of the leaves of their own of the word nodes**: the leaf of a cup on the leaf `o` of the expansion
carries the label of the start of the run of the letter `(o, 0)`; the leaf of a table entry, the colour, carries the
label `(0, 1)`, which names no variable, so that its start is the first slot of the colour (the colour is no run of
the auxiliary letters: its slot is that of the local tensor that starts it, moved along its wire). -/
def Record.extraLab (r : Record) (e : ℕ × ℕ × CExpr P.R.signature) : ℕ × ℕ :=
  match e.2.2 with
  | .table _ _ _ => (0, 1)
  | _ => (Record.letterVar Cat K r (e.2.1, 0), 0)

/-- **The decorated program of the walk on the expansion of a closed record.** -/
def Record.plusP0 (r : Record) : DecoProgram :=
  Record.plusDecoProgram Cat wl K r ++
    extrasOf (Cat.plusProgram r.program) (Record.extraLab Cat K r) (Record.plusD Cat K r)

/-- **The oracle table of the walk on the expansion of a closed record.** -/
def Record.plusTurns (r : Record) : List (ℕ × DecoSel P.R ℕ) :=
  turnsOf (Cat.plusProgram r.program) (Record.plusDecoProgram Cat wl K r).length (Record.plusD Cat K r)

theorem eraseDecorated_plusP0 (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    eraseDecorated (Record.plusP0 Cat wl K r) = Cat.plusProgram r.program ++
      (extrasOf (Cat.plusProgram r.program) (Record.extraLab Cat K r) (Record.plusD Cat K r)).mapIdx
        fun k n => n.eraseAt (k + (Record.plusDecoProgram Cat wl K r).length) := by
  unfold Record.plusP0
  rw [eraseDecorated_append, eraseDecorated_recordPlusDeco Cat wl K r hflat]

/-- **The expansion `D⁺` read over the decorated program of its walk is the expansion `D⁺`** (the field `hexp`). -/
theorem expandVars_plusP0 (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K) :
    CExpr.expandVars P.X (eraseDecorated (Record.plusP0 Cat wl K r)) (Record.plusD Cat K r) =
      CExpr.expandVars P.X (Record.plusWith Cat (Record.runStarts Cat K r) K r).1 (Record.plusD Cat K r) := by
  rw [eraseDecorated_plusP0 Cat wl K r hflat]
  exact expandVars_append P.X _ _ _ (Record.plusWith_portsBelow Cat _ K r hwt hcov)

end SymPlGH.Paper.Section14Record
