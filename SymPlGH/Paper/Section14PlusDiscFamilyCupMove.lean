module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTree

/-! Inserting a cup by descending a single path through the prefix encoding (Lemma 14.36). -/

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


/-- Output so far, unread tokens and the remaining cut. An empty unread suffix
is a terminal state. -/
abbrev CupScan (P : PlusData) := List (DTok P) × List (DTok P) × ℕ

abbrev cupScanB (P : PlusData) : BitEncoding (CupScan P) :=
  prodBitEncoding (dtoksBits P) (prodBitEncoding (dtoksBits P) NB)

def cupBlank : DTok P := (6, [], none, [], 0)

def cupBendTok (X : List SItem) : DTok P := (3, [[], X], none, [], 2 * sWLen Cat ws X)

/-- Put the old disc and a new bend in the two slots of a fresh body. -/
def cupRim (X : List SItem) (n : ℕ) (t : DTok P) (r : List (DTok P)) : CupScan P :=
  let z := takeDTrees (t :: r)
  let h : DTok P := (0, [t.2.1.getD 0 []], none, [], t.2.2.2.2 + 2 * sWLen Cat ws X)
  let b : DTok P := (7, [], none, [], 0)
  let x : DTok P := cupBendTok Cat ws X
  let u := if n = 0 then x :: b :: z.1 else z.1 ++ [b, x]
  (h :: b :: (u ++ cupBlank :: z.2), [], 0)

def cupReplace (w X : List SItem) (n : ℕ) : List SItem :=
  sTakeW Cat ws w n ++ (X ++ sDualW X) ++ sDropW Cat ws w n

def cupInterior (X : List SItem) (n : ℕ) (t : DTok P) (r : List (DTok P)) : CupScan P :=
  let p := t.2.1.getD 0 []
  let L := t.2.1.getD 1 []
  let Y := t.2.1.getD 2 []
  let R := t.2.1.getD 3 []
  let m := t.2.2.2.2 + 2 * sWLen Cat ws X
  let h : DTok P := (t.1, t.2.1, t.2.2.1, t.2.2.2.1, m)
  if t.1 = 1 ∨ t.1 = 2 then
    let z := takeDTrees r
    (h :: z.1, z.2, if t.1 = 1 then n else n - sWLen Cat ws L)
  else if t.1 = 3 then
    ((2, [[], L], none, [], m) :: (10, [L], none, [], 0) :: cupBendTok Cat ws X :: r, [], 0)
  else if t.1 = 4 then
    let left := decide (n ≤ sWLen Cat ws L)
    let L' := if left then cupReplace Cat ws L X n else L
    let R' := if left then R else cupReplace Cat ws R X (n - sWLen Cat ws L)
    ([(4, [p, L', Y, R'], t.2.2.1, [], sWLen Cat ws L' + sWLen Cat ws R')], r,
      if left then n else n + 2 * sWLen Cat ws Y)
  else ([h], r, n)

/-- At a body the next token distinguishes a following disc from a leg
or a terminator. This resolves the tie at the right endpoint of a leg. -/
def cupBodyEdit (X : List SItem) (n : ℕ) (t : DTok P) (r : List (DTok P)) : CupScan P :=
  let y := r.getD 0 cupBlank
  let b : DTok P := (7, [], none, [], 0)
  let x : DTok P := cupBendTok Cat ws X
  let w := t.2.1.getD 0 []
  let a := sWLen Cat ws w
  if t.1 = 6 then (b :: x :: cupBlank :: r, [], 0)
  else if t.1 = 7 then
    if n ≤ y.2.2.2.2 then ([b], r, n)
    else
      let z := takeDTrees r
      (b :: z.1, z.2, n - y.2.2.2.2)
  else if n < a ∨ (n = a ∧ y.1 ≠ 7) then
    ((8, [sTakeW Cat ws w n], none, [], 0) :: b :: x ::
      (8, [sDropW Cat ws w n], none, [], 0) :: r, [], 0)
  else ([t], r, n - a)

def cupEdit (X : List SItem) (n : ℕ) (t : DTok P) (r : List (DTok P)) : CupScan P :=
  if t.1 < 6 then
    if n = 0 ∨ t.2.2.2.2 ≤ n then cupRim Cat ws X n t r
    else cupInterior Cat ws X n t r
  else cupBodyEdit Cat ws X n t r

def cupTick (X : List SItem) (s : CupScan P) : CupScan P :=
  match s.2.1 with
  | [] => s
  | t :: r =>
    let e := cupEdit Cat ws X s.2.2 t r
    (s.1 ++ e.1, e.2)

end SymPlGH.Paper.Section14Record
