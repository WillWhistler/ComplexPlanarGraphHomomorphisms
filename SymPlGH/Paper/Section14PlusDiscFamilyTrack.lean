module

public import SymPlGH.Paper.Section14PlusDiscFamilyScanRules
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySymbolic

/-! Tracing the displacement of positions during cup insertion (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


abbrev CupTrace := List Step × ℕ
abbrev cupTraceB : BitEncoding CupTrace := prodBitEncoding stepsBits NB

abbrev TrackedScan (P : PlusData) := CupScan P × CupTrace
abbrev trackedScanB (P : PlusData) : BitEncoding (TrackedScan P) :=
  prodBitEncoding (cupScanB P) cupTraceB

/-- Position steps and action emitted at the current token. An intermediate
action is overwritten at the next token, so only terminal codes matter. -/
def cupFragment (n : ℕ) (t : DTok P) (r : List (DTok P)) : CupTrace :=
  let y := r.getD 0 cupBlank
  if t.1 < 6 then
    if n = 0 then ([], 0)
    else if t.2.2.2.2 ≤ n then ([], 1)
    else if t.1 = 0 then ([], 0)
    else if t.1 = 1 then ([Step.compR], 0)
    else if t.1 = 2 then (wrapStepsT, 0)
    else if t.1 = 3 then ([], 2)
    else if t.1 = 4 then ([Step.compL], 0)
    else ([Step.compR, Step.tens_l], 0)
  else if t.1 = 6 then ([], 4)
  else if t.1 = 7 then
    if n ≤ y.2.2.2.2 then ([Step.tens_l], 0) else ([Step.tens_r], 0)
  else
    let a := sWLen Cat ws (t.2.1.getD 0 [])
    if n < a ∨ (n = a ∧ y.1 ≠ 7) then ([], 3) else ([Step.tens_r], 0)

/-- Inserting the empty string traverses the same path as any actual cup. -/
def trackedTick (s : TrackedScan P) : TrackedScan P :=
  let c := s.1
  match c.2.1 with
  | [] => s
  | t :: r =>
    let z := cupFragment Cat ws c.2.2 t r
    (cupTick Cat ws [] c, s.2.1 ++ z.1, z.2)

theorem trackedTick_fst (s : TrackedScan P) : (trackedTick Cat ws s).1 = cupTick Cat ws [] s.1 := by
  rcases s with ⟨⟨a,(_|⟨t,r⟩),n⟩,p,k⟩ <;> rfl

theorem trackedTick_iter_fst (s : TrackedScan P) (k : ℕ) :
    ((trackedTick Cat ws)^[k] s).1 = (cupTick Cat ws [])^[k] s.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', trackedTick_fst, ih]

end SymPlGH.Paper.Section14Record
