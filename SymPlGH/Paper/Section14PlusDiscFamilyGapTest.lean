module

public import SymPlGH.Paper.Section14PlusDiscFamilyScanRules

/-! Deciding placeability along the descent of a cup (Lemma 14.36). -/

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


abbrev GapScan (P : PlusData) := CupScan P × Bool
abbrev gapScanB (P : PlusData) : BitEncoding (GapScan P) := prodBitEncoding (cupScanB P) BB

/-- A wrap excludes the two side strings, a bend its interior except
for the midpoint, and a front bend its final string. All boundaries pass. -/
def gapPass (n : ℕ) (t : DTok P) (r : List (DTok P)) : Bool :=
  let f := t.2.2.2.2
  let m := sWLen Cat ws (t.2.1.getD 1 [])
  if n = 0 ∨ f ≤ n then true
  else if t.1 = 2 then decide (m ≤ n) && decide (n + m ≤ f)
  else if t.1 = 3 then decide (n = m)
  else if t.1 = 5 then decide (n ≤ (r.getD 0 cupBlank).2.2.2.2)
  else true

def gapTick (s : GapScan P) : GapScan P :=
  let c := s.1
  match c.2.1 with
  | [] => s
  | t :: r => (cupTick Cat ws [] c, s.2 && gapPass Cat ws c.2.2 t r)

theorem gapTick_fst (s : GapScan P) : (gapTick Cat ws s).1 = cupTick Cat ws [] s.1 := by
  rcases s with ⟨⟨a, (_ | ⟨t,r⟩), n⟩, j⟩ <;> rfl

theorem gapTick_iter_fst (s : GapScan P) (k : ℕ) :
    ((gapTick Cat ws)^[k] s).1 = (cupTick Cat ws [])^[k] s.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gapTick_fst, ih]

end SymPlGH.Paper.Section14Record
