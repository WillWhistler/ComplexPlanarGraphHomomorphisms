module

public import SymPlGH.Paper.Section14RecordPlusEval
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts

/-!
# The data of the evaluation of `D⁺` as programs (Section 14.10; Lemma 14.23)

The data of the evaluation (`EvalData`) is computed in polynomial time when its tree of a detached tree, its ports of
the letters and of the bank wires, its labels and its decoders are programs (`EvalData.Programs`). Finite tables
(`tableLookupP`) and constants of a side (`sideConstP`) are programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run natProgram natProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run)

/-! ## Finite tables and constants of a side -/

section Tables

variable {Z B : Type} {eZ : BitEncoding Z} {eB : BitEncoding B}

/-- **The value of a number in a finite table**: the value of its first entry, a default if it has none. -/
def tableLookupP (tbl : List (ℕ × B)) (dflt : B) (key : Program Z ℕ eZ NB) : Program Z B eZ eB :=
  getDP (natProgram 0)
    (flatMapWithProgram (constant eZ (listBitEncoding (prodBitEncoding NB eB)) tbl)
      (ifProgram (equal.comp (((projectFirst NB eB).comp (entProgram _)).fanout (key.comp (projectSecond _ eZ))))
        (singleProgram ((projectSecond NB eB).comp (entProgram _))) (constant _ (listBitEncoding eB) [])))
    dflt

theorem tableLookupP_run (tbl : List (ℕ × B)) (dflt : B) (key : Program Z ℕ eZ NB) (z : Z) :
    (tableLookupP (eB := eB) tbl dflt key).run z =
      (tbl.flatMap fun p => if p.1 = key.run z then [p.2] else []).getD 0 dflt := by
  simp only [tableLookupP, getDP_run, natProgram_run, flatMapWithProgram_run, constant_run]
  congr 1
  apply List.flatMap_congr
  intro p _
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, entProgram_run, projectSecond_run, equal_run,
    singleProgram_run, constant_run]
  by_cases h : p.1 = key.run z <;> simp [h]

theorem getD_flatMap_table_of_mem (tbl : List ℕ) (f : ℕ → B) (dflt : B) {k : ℕ} (hk : k ∈ tbl) :
    ((tbl.map fun b => (b, f b)).flatMap fun p => if p.1 = k then [p.2] else []).getD 0 dflt = f k := by
  induction tbl with
  | nil => cases hk
  | cons b tbl ih =>
      simp only [List.map_cons, List.flatMap_cons]
      by_cases hb : b = k
      · subst hb; simp
      · rw [if_neg hb, List.nil_append]
        exact ih (by simpa [Ne.symm hb] using hk)

/-- **A constant of a side**, as a program. -/
def sideConstP (f : Bool → ℕ) (s : Program Z Bool eZ BB) : Program Z ℕ eZ NB :=
  ifProgram s (constant eZ NB (f true)) (constant eZ NB (f false))

@[simp] theorem sideConstP_run (f : Bool → ℕ) (s : Program Z Bool eZ BB) (z : Z) :
    (sideConstP f s).run z = f (s.run z) := by
  cases h : s.run z <;> simp [sideConstP, ifProgram_run, h, constant_run]

end Tables

/-! ## The programs of the data of the evaluation -/

variable {P : PlusData}

/-- **The programs of the data of the evaluation**: the tree of the strand of a detached tree on a side, the port of a
letter, the port of the bank wire of a detached tree, the labels of the unit, the split, the strips and the leaves of
the island cores of a side, and the numbers of the decoder coupons of the listed readouts of a side. The label of the
closure is read at the bank wires only, and the label and the string of a listed readout at the listed readouts only,
by separate programs. -/
structure EvalData.Programs (Ev : EvalData (P := P)) where
  gt : Program (Bool × (RTree × WordProgram)) GPTree (prodBitEncoding BB (prodBitEncoding rtreeBits programBits))
    gptreeBits
  gt_run : ∀ s t ws, gt.run (s, (t, ws)) = Ev.gt s t ws
  leafP : Program (WordProgram × Letter) (ℕ × Bool) (prodBitEncoding programBits PB) PB
  leafP_run : ∀ ws a, leafP.run (ws, a) = Ev.leafP ws a
  bankP : Program (WordProgram × ℕ) (ℕ × Bool) (prodBitEncoding programBits NB) PB
  bankP_run : ∀ ws b, bankP.run (ws, b) = Ev.bankP ws b
  labCu : Program Bool ℕ BB NB
  labCu_run : ∀ s, labCu.run s = Ev.labCu s
  labDp : Program Bool ℕ BB NB
  labDp_run : ∀ s, labDp.run s = Ev.labDp s
  labSl : Program Bool ℕ BB NB
  labSl_run : ∀ s, labSl.run s = Ev.labSl s
  labDl : Program Bool ℕ BB NB
  labDl_run : ∀ s, labDl.run s = Ev.labDl s
  decs : Program (Bool × ℕ) (Option ℕ) (prodBitEncoding BB NB) (optionBitEncoding NB)
  decs_run : ∀ s l, decs.run (s, l) = (Ev.decs s l).map Fin.val

end SymPlGH.Paper.Section14Record
