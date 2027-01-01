module

public import SymPlGH.Problem.Counting.CountingPathVerifierCore

/-!
# The structured program of the witness test

See Theorem 39.5. The witness test with lists of physical length (`acceptPhys`) as a structured program on the
pair of the fields of the input and the block values of the witness (`acceptPhysProgram`), and the complete test on
the pair of raw words (`acceptWordProgram`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev CountingPathVerifierProgram.N := natBitEncoding
open CountingPathVerifierProgram
abbrev B_countingPathVerifierProgram := boolBitEncoding
abbrev CountingPathVerifierProgram.LN := listBitEncoding natBitEncoding
abbrev EX := prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)

section Helpers

variable {X : Type} {eX : BitEncoding X}

/-- Select an entry of a computed list at a computed index, with a default. -/
def selP {α : Type} (eα : BitEncoding α) (d : α) (idx : Program X ℕ eX N)
    (lst : Program X (List α) eX (listBitEncoding eα)) : Program X α eX eα :=
  (selectFramedListGetD eα d).comp (idx.fanout lst)

@[simp] theorem selP_run {α : Type} (eα : BitEncoding α) (d : α) (idx : Program X ℕ eX N)
    (lst : Program X (List α) eX (listBitEncoding eα)) (x : X) :
    (selP eα d idx lst).run x = (lst.run x).getD (idx.run x) d := by
  simp [selP, Program.comp_run, Program.fanout_run, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- Drop a computed number of entries of a computed list. -/
def dropP (idx : Program X ℕ eX N) (lst : Program X (List ℕ) eX LN) : Program X (List ℕ) eX LN :=
  (dropVariableFramedList natBitEncoding).comp (idx.fanout lst)

@[simp] theorem dropP_run (idx : Program X ℕ eX N) (lst : Program X (List ℕ) eX LN) (x : X) :
    (dropP idx lst).run x = (lst.run x).drop (idx.run x) := rfl

/-- Take a computed number of entries of a computed list. -/
def takeP (idx : Program X ℕ eX N) (lst : Program X (List ℕ) eX LN) : Program X (List ℕ) eX LN :=
  (takeFramedList natBitEncoding).comp (idx.fanout lst)

@[simp] theorem takeP_run (idx : Program X ℕ eX N) (lst : Program X (List ℕ) eX LN) (x : X) :
    (takeP idx lst).run x = (lst.run x).take (idx.run x) := rfl

/-- The sum of two computed naturals. -/
def addP (a b : Program X ℕ eX N) : Program X ℕ eX N :=
  add.comp (a.fanout b)

@[simp] theorem addP_run (a b : Program X ℕ eX N) (x : X) : (addP a b).run x = a.run x + b.run x := by
  simp [addP, Program.comp_run, Program.fanout_run, add_run]

/-- Read a computed list at a computed list of indices, with default zero. -/
def gatherP (tbl idx : Program X (List ℕ) eX LN) : Program X (List ℕ) eX LN :=
  (gatherFramedList natBitEncoding 0).comp (tbl.fanout idx)

@[simp] theorem gatherP_run (tbl idx : Program X (List ℕ) eX LN) (x : X) :
    (gatherP tbl idx).run x = (idx.run x).map fun i => (tbl.run x).getD i 0 := by
  simp [gatherP, Program.comp_run, Program.fanout_run, List.getD_eq_getElem?_getD]

/-- Pair two computed lists by position, with a default for a missing second entry. -/
def zipP {α β : Type} (eα : BitEncoding α) (eβ : BitEncoding β) (d : β)
    (f : Program X (List α) eX (listBitEncoding eα)) (g : Program X (List β) eX (listBitEncoding eβ)) :
    Program X (List (α × β)) eX (listBitEncoding (prodBitEncoding eα eβ)) :=
  (zipFramedListsWithDefault eα eβ d).comp (f.fanout g)

@[simp] theorem zipP_run {α β : Type} (eα : BitEncoding α) (eβ : BitEncoding β) (d : β)
    (f : Program X (List α) eX (listBitEncoding eα)) (g : Program X (List β) eX (listBitEncoding eβ)) (x : X) :
    (zipP eα eβ d f g).run x = (f.run x).mapIdx fun i a => (a, ((g.run x)[i]?).getD d) := rfl

end Helpers

section Lists

/-- The fields. -/
def vsP : Program (List ℕ × List ℕ) (List ℕ) EX LN := projectFirst LN LN
/-- The witness block values. -/
def wsP : Program (List ℕ × List ℕ) (List ℕ) EX LN := projectSecond LN LN
/-- A constant natural. -/
def cP (k : ℕ) : Program (List ℕ × List ℕ) ℕ EX N := constant EX N k
/-- The field `k`. -/
def fieldP (k : ℕ) : Program (List ℕ × List ℕ) ℕ EX N := selP N 0 (cP k) vsP

/-- The edge sources. -/
def srcsP : Program (List ℕ × List ℕ) (List ℕ) EX LN := takeP (fieldP 3) (dropP (cP 4) vsP)
/-- The edge targets. -/
def dstsP : Program (List ℕ × List ℕ) (List ℕ) EX LN := takeP (fieldP 3) (dropP (addP (cP 4) (fieldP 3)) vsP)
/-- The colours. -/
def colP : Program (List ℕ × List ℕ) (List ℕ) EX LN := takeP (fieldP 0) wsP
/-- The path indices after `j`. -/
def pathP : Program (List ℕ × List ℕ) (List ℕ) EX LN := takeP (fieldP 3) (dropP (fieldP 0) wsP)
/-- The residues. -/
def resP : Program (List ℕ × List ℕ) (List ℕ) EX LN :=
  takeP (successor.comp (fieldP 3)) (dropP (addP (fieldP 0) (fieldP 3)) wsP)
/-- The remaining blocks. -/
def tailP : Program (List ℕ × List ℕ) (List ℕ) EX LN :=
  dropP (addP (addP (fieldP 0) (fieldP 3)) (successor.comp (fieldP 3))) wsP
/-- The path `j, p₁, …`. -/
def pjP : Program (List ℕ × List ℕ) (List ℕ) EX LN := (consFramedList natBitEncoding).comp ((fieldP 1).fanout pathP)
/-- The positions of the residues. -/
def tsP : Program (List ℕ × List ℕ) (List ℕ) EX LN :=
  (mapFramedList (projectFirst N N)).comp ((enumerateFramedList natBitEncoding).comp resP)
/-- The colours of the sources at the positions. -/
def aP : Program (List ℕ × List ℕ) (List ℕ) EX LN := gatherP colP (gatherP srcsP tsP)
/-- The colours of the targets at the positions. -/
def bP : Program (List ℕ × List ℕ) (List ℕ) EX LN := gatherP colP (gatherP dstsP tsP)
/-- The path index at each position. -/
def ptP : Program (List ℕ × List ℕ) (List ℕ) EX LN := gatherP pjP tsP
/-- The next path index at each position. -/
def pnP : Program (List ℕ × List ℕ) (List ℕ) EX LN := gatherP pjP ((mapFramedList successor).comp tsP)

abbrev E1 := prodBitEncoding natBitEncoding natBitEncoding
abbrev E3 := prodBitEncoding E1 E1
abbrev E4 := prodBitEncoding E3 natBitEncoding
abbrev EY := prodBitEncoding E4 natBitEncoding

/-- The rows `((((t, a), (b, p)), p'), l)` at the positions of the residues. -/
def rowsP : Program (List ℕ × List ℕ) (List ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ)) EX (listBitEncoding EY) :=
  (attachRetainedToFramedList E4 natBitEncoding).comp
    ((zipP E3 N 0 (zipP E1 E1 (0, 0) (zipP N N 0 tsP aP) (zipP N N 0 bP ptP)) pnP).fanout (fieldP 3))

end Lists

section Rows

variable {q : ℕ} (P : Presentation q)

/-- The row projections. -/
def lY : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N := projectSecond E4 N
def r4Y : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) EY E4 := projectFirst E4 N
def pnY : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N := (projectSecond E3 N).comp r4Y
def r3Y : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ((ℕ × ℕ) × (ℕ × ℕ)) EY E3 := (projectFirst E3 N).comp r4Y
def tY : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N := ((projectFirst N N).comp (projectFirst E1 E1)).comp r3Y
def aY : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N := ((projectSecond N N).comp (projectFirst E1 E1)).comp r3Y
def bY : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N := ((projectFirst N N).comp (projectSecond E1 E1)).comp r3Y
def pY : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N := ((projectSecond N N).comp (projectSecond E1 E1)).comp r3Y

/-- The absolute value of the factor of a row. -/
def magClient : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) ℕ EY N :=
  let tableVal := selP N 0 pnY (selP LN [] pY (selP (listBitEncoding LN) [] bY
    (selP (listBitEncoding (listBitEncoding LN)) [] aY
      (constant EY (listBitEncoding (listBitEncoding (listBitEncoding LN))) (absTable P)))))
  let unitVal := selP N 0 pY (constant EY LN (absUnit P))
  (selectByBool N).comp ((lessThan.comp (tY.fanout lY)).fanout (tableVal.fanout unitVal))

/-- The sign of the factor of a row. -/
def negClient : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) Bool EY B_countingPathVerifierProgram :=
  let tableVal := selP B_countingPathVerifierProgram false pnY (selP (listBitEncoding B_countingPathVerifierProgram) [] pY (selP (listBitEncoding (listBitEncoding B_countingPathVerifierProgram)) [] bY
    (selP (listBitEncoding (listBitEncoding (listBitEncoding B_countingPathVerifierProgram))) [] aY
      (constant EY (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding B_countingPathVerifierProgram)))) (negTable P)))))
  let unitVal := selP B_countingPathVerifierProgram false pY (constant EY (listBitEncoding B_countingPathVerifierProgram) (negUnit P))
  (selectByBool B_countingPathVerifierProgram).comp ((lessThan.comp (tY.fanout lY)).fanout (tableVal.fanout unitVal))

theorem magClient_run (t a b p p' l : ℕ) :
    (magClient P).run ((((t, a), (b, p)), p'), l) =
      if t < l then ((((absTable P).getD a []).getD b []).getD p []).getD p' 0 else (absUnit P).getD p 0 := by
  simp [magClient, Program.comp_run, Program.fanout_run, lessThan_run, lY, r4Y, pnY, r3Y, tY, aY, bY, pY,
    constant_run, projectFirst_run, projectSecond_run]

theorem negClient_run (t a b p p' l : ℕ) :
    (negClient P).run ((((t, a), (b, p)), p'), l) =
      if t < l then ((((negTable P).getD a []).getD b []).getD p []).getD p' false else (negUnit P).getD p false := by
  simp [negClient, Program.comp_run, Program.fanout_run, lessThan_run, lY, r4Y, pnY, r3Y, tY, aY, bY, pY,
    constant_run, projectFirst_run, projectSecond_run]

end Rows

section Core

variable {q : ℕ} (P : Presentation q)

/-- The absolute values of the factors at the positions of the residues. -/
def magsP : Program (List ℕ × List ℕ) (List ℕ) EX LN := (mapFramedList (magClient P)).comp rowsP

/-- The signs of the factors at the positions of the residues. -/
def negsP : Program (List ℕ × List ℕ) (List Bool) EX (listBitEncoding B_countingPathVerifierProgram) := (mapFramedList (negClient P)).comp rowsP

/-- A Boolean as the natural zero or one. -/
def boolToNatP : Program Bool ℕ B_countingPathVerifierProgram N :=
  (selectByBool N).comp ((Program.identity B_countingPathVerifierProgram).fanout ((constant B_countingPathVerifierProgram N 1).fanout (constant B_countingPathVerifierProgram N 0)))

@[simp] theorem boolToNatP_run (b : Bool) : boolToNatP.run b = b.toNat := by
  cases b <;> rfl

/-- The conjunction of two computed Booleans. -/
def andP {X : Type} {eX : BitEncoding X} (c d : Program X Bool eX B_countingPathVerifierProgram) : Program X Bool eX B_countingPathVerifierProgram :=
  andBoolProgram.comp (c.fanout d)

@[simp] theorem andP_run {X : Type} {eX : BitEncoding X} (c d : Program X Bool eX B_countingPathVerifierProgram) (x : X) :
    (andP c d).run x = (c.run x && d.run x) := rfl

/-- Every entry of a computed list of naturals is below a constant. -/
def allLtP (m : ℕ) (lst : Program (List ℕ × List ℕ) (List ℕ) EX LN) : Program (List ℕ × List ℕ) Bool EX B_countingPathVerifierProgram :=
  allBoolFramedListProgram.comp
    ((mapFramedList (lessThan.comp ((Program.identity N).fanout (constant N N m)))).comp lst)

/-- **The witness test with lists of physical length, as a structured program.** -/
def acceptPhysCore : Program (List ℕ × List ℕ) Bool EX B_countingPathVerifierProgram :=
  let c1 := lessThan.comp ((fieldP 1).fanout (cP P.field.dimension))
  let c2 := allLtP q colP
  let c3 := allLtP P.field.dimension pathP
  let c4 := equal.comp (((lengthFramedList natBitEncoding).comp resP).fanout (successor.comp (fieldP 3)))
  let c5 := allBoolFramedListProgram.comp ((mapFramedList lessThan).comp (zipP N N 0 resP (magsP P)))
  let c6 := allBoolFramedListProgram.comp
    ((mapFramedList (equal.comp ((Program.identity N).fanout (constant N N 0)))).comp tailP)
  let c7 := equal.comp ((boolToNatP.comp (parity.comp (naturalListSum.comp
    ((mapFramedList boolToNatP).comp (negsP P))))).fanout (fieldP 2))
  andP (andP (andP (andP (andP (andP c1 c2) c3) c4) c5) c6) c7

end Core

end SymPlGH.GHStatement.CountingEvaluation
