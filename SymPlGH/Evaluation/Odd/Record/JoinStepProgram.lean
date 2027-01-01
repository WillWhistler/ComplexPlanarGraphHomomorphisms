module

public import SymPlGH.Evaluation.Odd.Record.JoinCandProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Conditional

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of a join from its candidate tables, as a program

See Section 15.

From the candidate tables `CT` of all keys of a join, the list of its test keys and its Gram key, the program
`coreProgram` computes the tables of the family of the node, following `JoinCore`: the trace Gram, its flagged
columns, the rows of the compressed tests, the kernel vectors (`kernelBasisProgram`), `Γ`, the right sides, the
solutions (`solveSquare`), the coefficients, the Gram of the projected candidates, its flagged columns and the
blocks of every key on the family. Each stage is a program from the input with its value `Spec.*` on lists
(`coreProgram_run`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Statement.FieldSolve SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "UL" => listBitEncoding unitBitEncoding

/-- The input of the core: the candidate tables, the test keys and the Gram key. -/
abbrev CoreIn (K : Type) := Tab K × (List ℕ × ℕ)

/-- The encoding of the input of the core. -/
abbrev coreInBits : BitEncoding (CoreIn P.K) := prodBitEncoding K5 (prodBitEncoding NL NB)

local notation "XB" => coreInBits P

/-! ## Stages -/

/-- The candidate tables. -/
def ctProgram : Program (CoreIn P.K) (Tab P.K) XB K5 := projectFirst K5 _

/-- The Gram block table. -/
def gramBlkProgram : Program (CoreIn P.K) (Blk P.K) XB K4 :=
  (getAt K4 []).comp (((projectSecond NL NB).comp (projectSecond K5 _)).fanout (ctProgram P))

/-- The test block tables. -/
def testBlksProgram : Program (CoreIn P.K) (List (Blk P.K)) XB (listBitEncoding K4) :=
  mapOver ((projectFirst NL NB).comp (projectSecond K5 _))
    ((getAt K4 []).comp ((projectFirst NB XB).fanout ((ctProgram P).comp (projectSecond NB XB))))

/-- The candidate indices. -/
def candIdxProgram : Program (CoreIn P.K) (List ℕ) XB NL := (rangeLen K3).comp (gramBlkProgram P)

/-- The trace Gram entry `∑_t G_{(j, t), (j', t)}`. -/
def gtrValue {K : Type} [AddCommMonoid K] (c : ℕ) (G : Blk K) (j j' : ℕ) : K :=
  ((List.range c).map fun t => blkAt G j t j' t).sum

/-- **The trace Gram.** -/
def gtrProgram (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  let X1 := prodBitEncoding NB XB
  let X2 := prodBitEncoding NB X1
  let tEntry : Program (ℕ × (ℕ × (ℕ × CoreIn P.K))) P.K (prodBitEncoding NB X2) KB :=
    let t := projectFirst NB X2
    let j' := (projectFirst NB X1).comp (projectSecond NB X2)
    let j := (projectFirst NB XB).comp ((projectSecond NB X1).comp (projectSecond NB X2))
    let G := (gramBlkProgram P).comp ((projectSecond NB XB).comp ((projectSecond NB X1).comp (projectSecond NB X2)))
    (blkAtProgram P).comp ((j.fanout (t.fanout (j'.fanout t))).fanout G)
  let inner : Program (ℕ × (ℕ × CoreIn P.K)) P.K X2 KB :=
    P.fieldListSum.comp (mapOver (constant X2 NL (List.range c)) tEntry)
  mapOver (candIdxProgram P) (mapOver ((candIdxProgram P).comp (projectSecond NB XB)) inner)

/-- Running the trace program on a core input gives the matrix of trace values of its Gram blocks. -/
theorem gtrProgram_run (c : ℕ) (x : CoreIn P.K) :
    (gtrProgram P c).run x =
      (List.range ((x.1[x.2.2]?.getD []).length)).map fun j =>
        (List.range ((x.1[x.2.2]?.getD []).length)).map fun j' => gtrValue c (x.1[x.2.2]?.getD []) j j' := by
  simp [gtrProgram, candIdxProgram, gramBlkProgram, ctProgram, gtrValue]

/-- Unit marks of the length of a list. -/
def marksOf {α : Type} {E : BitEncoding α} : Program (List α) (List Unit) (listBitEncoding E) UL :=
  Phase.Solve.constLike (e := E) unitBitEncoding ()

/-- Running `marksOf` replaces every entry of the list by the unit. -/
@[simp] theorem marksOf_run {α : Type} {E : BitEncoding α} (l : List α) :
    (marksOf (E := E)).run l = l.map fun _ => () := rfl

/-- **The flagged candidates.** -/
def s1Program (c : ℕ) : Program (CoreIn P.K) (List ℕ) XB NL :=
  (flagIdx P).comp ((gtrProgram P c).fanout (marksOf.comp (gtrProgram P c)))

/-- The first selection program is the flagged-index program run on the trace matrix. -/
theorem s1Program_run (c : ℕ) (x : CoreIn P.K) :
    (s1Program P c).run x = (flagIdx P).run ((gtrProgram P c).run x, ((gtrProgram P c).run x).map fun _ => ()) := by
  simp only [s1Program, Program.comp_run, Program.fanout_run, marksOf_run]

/-- **The rows of the compressed tests**, in the order `(q, i, t, t')`. -/
def testRowsProgram (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  let X1 := prodBitEncoding K4 XB
  let X2 := prodBitEncoding NB X1
  let X3 := prodBitEncoding NB X2
  let X4 := prodBitEncoding NB X3
  let X5 := prodBitEncoding NB X4
  -- context at an entry: (j, (t', (t, (i, (W, x)))))
  let x5 : Program _ (CoreIn P.K) X5 XB := (projectSecond K4 XB).comp ((projectSecond NB X1).comp
    ((projectSecond NB X2).comp ((projectSecond NB X3).comp (projectSecond NB X4))))
  let W5 : Program _ (Blk P.K) X5 K4 := (projectFirst K4 XB).comp ((projectSecond NB X1).comp
    ((projectSecond NB X2).comp ((projectSecond NB X3).comp (projectSecond NB X4))))
  let i5 : Program _ ℕ X5 NB := (projectFirst NB X1).comp
    ((projectSecond NB X2).comp ((projectSecond NB X3).comp (projectSecond NB X4)))
  let t5 : Program _ ℕ X5 NB := (projectFirst NB X2).comp ((projectSecond NB X3).comp (projectSecond NB X4))
  let t'5 : Program _ ℕ X5 NB := (projectFirst NB X3).comp (projectSecond NB X4)
  let j5 : Program _ ℕ X5 NB := projectFirst NB X4
  let entry : Program _ P.K X5 KB :=
    P.subtractionProgram.comp
      (((blkAtProgram P).comp ((i5.fanout (t5.fanout (j5.fanout t'5))).fanout W5)).fanout
        ((blkAtProgram P).comp ((i5.fanout (t5.fanout (j5.fanout t'5))).fanout ((gramBlkProgram P).comp x5))))
  let x4 : Program _ (CoreIn P.K) X4 XB := (projectSecond K4 XB).comp ((projectSecond NB X1).comp
    ((projectSecond NB X2).comp (projectSecond NB X3)))
  let row : Program _ (List P.K) X4 KL := mapOver ((s1Program P c).comp x4) entry
  let lvl3 : Program _ (List (List P.K)) X3 KLL := mapOver (constant X3 NL (List.range c)) row
  let lvl2 : Program _ (List (List (List P.K))) X2 K3 := mapOver (constant X2 NL (List.range c)) lvl3
  let x1 : Program _ (CoreIn P.K) X1 XB := projectSecond K4 XB
  let lvl1 : Program _ (List (List (List (List P.K)))) X1 K4 := mapOver ((s1Program P c).comp x1) lvl2
  let all : Program _ (List (List (List (List (List P.K))))) XB K5 := mapOver (testBlksProgram P) lvl1
  (flattenFramedList KL).comp ((flattenFramedList KLL).comp ((flattenFramedList K3).comp all))

/-- Running the test rows program gives, for each test block, selected index and colour pair, the differences of the
test block and the Gram block entries over the selection. -/
theorem testRowsProgram_run (c : ℕ) (x : CoreIn P.K) :
    (testRowsProgram P c).run x =
      ((testBlksProgram P).run x).flatMap fun W => ((s1Program P c).run x).flatMap fun i =>
        (List.range c).flatMap fun t => (List.range c).map fun t' => ((s1Program P c).run x).map fun j =>
          blkAt W i t j t' - blkAt (x.1[x.2.2]?.getD []) i t j t' := by
  simp [testRowsProgram, gramBlkProgram, ctProgram, List.flatMap_def, List.flatten_flatten, Function.comp_def]

variable (conj : P.K →+* P.K)

/-- **The kernel vectors** of the unflagged columns of the test rows. -/
def kmatProgram (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  (kernelBasisProgram P).comp ((testRowsProgram P c).fanout (marksOf.comp (s1Program P c)))

/-- The entry of a list of rows (zero off the list). -/
def at2Program : Program ((ℕ × ℕ) × List (List P.K)) P.K (prodBitEncoding (prodBitEncoding NB NB) KLL) KB :=
  (getAt KB 0).comp (((projectSecond NB NB).comp (projectFirst _ KLL)).fanout
    ((getAt KL []).comp (((projectFirst NB NB).comp (projectFirst _ KLL)).fanout (projectSecond _ KLL))))

/-- Running `at2Program` reads entry `(i, j)` of a list of rows, with zero for missing entries. -/
@[simp] theorem at2Program_run (i j : ℕ) (A : List (List P.K)) :
    (at2Program P).run ((i, j), A) = (A[i]?.getD [])[j]?.getD 0 := rfl

/-- **The trace Gram on the flagged candidates**: `gtr[s₁ j][s₁ j']`. -/
def gtrSP (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  let X1 := prodBitEncoding NB XB
  let X2 := prodBitEncoding NB X1
  let x2 : Program _ (CoreIn P.K) X2 XB := (projectSecond NB XB).comp (projectSecond NB X1)
  let entry : Program _ P.K X2 KB := (at2Program P).comp
    ((((projectFirst NB XB).comp (projectSecond NB X1)).fanout (projectFirst NB X1)).fanout ((gtrProgram P c).comp x2))
  mapOver (s1Program P c) (mapOver ((s1Program P c).comp (projectSecond NB XB)) entry)

/-- Running `gtrSP` gives the trace matrix restricted to the first selection. -/
theorem gtrSP_run (c : ℕ) (x : CoreIn P.K) :
    (gtrSP P c).run x = ((s1Program P c).run x).map fun j => ((s1Program P c).run x).map fun j' =>
      (((gtrProgram P c).run x)[j]?.getD [])[j']?.getD 0 := by
  simp [gtrSP]

/-- **The columns of the trace Gram at the flagged candidates**: `gtr[s₁ j][α]`. -/
def gtrColsProgram (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  let X1 := prodBitEncoding NB XB
  let X2 := prodBitEncoding NB X1
  let x2 : Program _ (CoreIn P.K) X2 XB := (projectSecond NB XB).comp (projectSecond NB X1)
  let entry : Program _ P.K X2 KB := (at2Program P).comp
    (((projectFirst NB X1).fanout ((projectFirst NB XB).comp (projectSecond NB X1))).fanout ((gtrProgram P c).comp x2))
  mapOver (candIdxProgram P) (mapOver ((s1Program P c).comp (projectSecond NB XB)) entry)

/-- Running `gtrColsProgram` gives the trace entries between the first selection and all candidates. -/
theorem gtrColsProgram_run (c : ℕ) (x : CoreIn P.K) :
    (gtrColsProgram P c).run x = ((candIdxProgram P).run x).map fun α => ((s1Program P c).run x).map fun j =>
      (((gtrProgram P c).run x)[j]?.getD [])[α]?.getD 0 := by
  simp [gtrColsProgram]

/-- **`Γ = K^* G K`** on the flagged candidates. -/
def gamProgram (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  (rowsDot P).comp (((conjRows P conj).comp (kmatProgram P c)).fanout ((rowsDot P).comp ((kmatProgram P c).fanout (gtrSP P c))))

/-- **The right sides** `K^* G e_α`. -/
def rhsP (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  (rowsDot P).comp ((gtrColsProgram P c).fanout ((conjRows P conj).comp (kmatProgram P c)))

/-- **The solutions** `λ_α`. -/
def lamP (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  (mapFramedList ((solveSquare P).comp (swapProduct KL KLL))).comp
    ((attachRetainedToFramedList KL KLL).comp ((rhsP P conj c).fanout (gamProgram P conj c)))

/-- **The coefficients** `λ_α K` over the flagged candidates. -/
def coefProgram (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  (rowsDot P).comp ((lamP P conj c).fanout ((transposeBy P).comp ((kmatProgram P c).fanout
    ((rangeLen NB).comp (s1Program P c)))))

/-- **The Gram of the projected candidates.** -/
def hgP (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  (rowsDot P).comp (((conjRows P conj).comp (coefProgram P conj c)).fanout
    ((rowsDot P).comp ((coefProgram P conj c).fanout (gtrSP P c))))

/-- **The family of the node**: the flagged projected candidates. -/
def s2Program (c : ℕ) : Program (CoreIn P.K) (List ℕ) XB NL :=
  (flagIdx P).comp ((hgP P conj c).fanout (marksOf.comp (hgP P conj c)))

/-- The coefficients of the members of the family. -/
def c2Program (c : ℕ) : Program (CoreIn P.K) (List (List P.K)) XB KLL :=
  mapOver (s2Program P conj c) ((getAt KL []).comp ((projectFirst NB XB).fanout ((coefProgram P conj c).comp (projectSecond NB XB))))

/-- **The blocks of every key on the family**, indexed `[o][t][t'][σ][σ']`. -/
def outAllProgram (c : ℕ) : Program (CoreIn P.K) (List (List (List (List (List P.K))))) XB K5 :=
  let X1 := prodBitEncoding NB XB
  let X2 := prodBitEncoding NB X1
  let X3 := prodBitEncoding NB X2
  let x3 : Program _ (CoreIn P.K) X3 XB := (projectSecond NB XB).comp ((projectSecond NB X1).comp (projectSecond NB X2))
  let o3 : Program _ ℕ X3 NB := (projectFirst NB XB).comp ((projectSecond NB X1).comp (projectSecond NB X2))
  let t3 : Program _ ℕ X3 NB := (projectFirst NB X1).comp (projectSecond NB X2)
  let t'3 : Program _ ℕ X3 NB := projectFirst NB X2
  let X4 := prodBitEncoding NB X3
  let X5 := prodBitEncoding NB X4
  let x5 : Program _ (CoreIn P.K) X5 XB := x3.comp ((projectSecond NB X3).comp (projectSecond NB X4))
  let blk5 : Program _ (Blk P.K) X5 K4 := (getAt K4 []).comp
    ((o3.comp ((projectSecond NB X3).comp (projectSecond NB X4))).fanout ((ctProgram P).comp x5))
  let mEntry : Program _ P.K X5 KB := (blkAtProgram P).comp
    ((((projectFirst NB X3).comp (projectSecond NB X4)).fanout
      ((t3.comp ((projectSecond NB X3).comp (projectSecond NB X4))).fanout
        ((projectFirst NB X4).fanout (t'3.comp ((projectSecond NB X3).comp (projectSecond NB X4)))))).fanout blk5)
  let mo : Program _ (List (List P.K)) X3 KLL :=
    mapOver ((s1Program P c).comp x3) (mapOver ((s1Program P c).comp (x3.comp (projectSecond NB X3))) mEntry)
  let out : Program _ (List (List P.K)) X3 KLL :=
    (rowsDot P).comp (((conjRows P conj).comp ((c2Program P conj c).comp x3)).fanout
      ((rowsDot P).comp (((c2Program P conj c).comp x3).fanout mo)))
  mapOver ((rangeLen K4).comp (ctProgram P)) (mapOver (constant X1 NL (List.range c))
    (mapOver (constant X2 NL (List.range c)) out))

/-- **The tables of the node**: the blocks of every key on the family, rearranged to `[σ][t][σ'][t']`. -/
def coreProgram (c : ℕ) : Program (CoreIn P.K) (Tab P.K) XB K5 :=
  let Y := prodBitEncoding NB XB
  let Y1 := prodBitEncoding NB Y
  let Y2 := prodBitEncoding NB Y1
  let Y3 := prodBitEncoding NB Y2
  let Y4 := prodBitEncoding NB Y3
  let y4 : Program _ _ Y4 Y := (projectSecond NB Y).comp ((projectSecond NB Y1).comp
    ((projectSecond NB Y2).comp (projectSecond NB Y3)))
  let x4 : Program _ (CoreIn P.K) Y4 XB := (projectSecond NB XB).comp y4
  let o4 : Program _ ℕ Y4 NB := (projectFirst NB XB).comp y4
  let σ4 : Program _ ℕ Y4 NB := (projectFirst NB Y).comp ((projectSecond NB Y1).comp
    ((projectSecond NB Y2).comp (projectSecond NB Y3)))
  let t4 : Program _ ℕ Y4 NB := (projectFirst NB Y1).comp ((projectSecond NB Y2).comp (projectSecond NB Y3))
  let σ'4 : Program _ ℕ Y4 NB := (projectFirst NB Y2).comp (projectSecond NB Y3)
  let t'4 : Program _ ℕ Y4 NB := projectFirst NB Y3
  let blk4 : Program _ (Blk P.K) Y4 K4 := (getAt K4 []).comp (o4.fanout ((outAllProgram P conj c).comp x4))
  let entry : Program _ P.K Y4 KB := (blkAtProgram P).comp ((t4.fanout (t'4.fanout (σ4.fanout σ'4))).fanout blk4)
  let fam : Program _ (List ℕ) Y NL := (rangeLen KL).comp ((c2Program P conj c).comp (projectSecond NB XB))
  let blk : Program _ (Blk P.K) Y K4 :=
    mapOver fam (mapOver (constant Y1 NL (List.range c))
      (mapOver (fam.comp ((projectSecond NB Y).comp (projectSecond NB Y1)))
        (mapOver (constant Y3 NL (List.range c)) entry)))
  mapOver ((rangeLen K4).comp (outAllProgram P conj c)) blk

/-- Running the core program gives the output blocks of the join arranged by operator, selected pair and colour pair.
-/
theorem coreProgram_run (c : ℕ) (x : CoreIn P.K) :
    (coreProgram P conj c).run x =
      (List.range ((outAllProgram P conj c).run x).length).map fun o =>
        (List.range ((c2Program P conj c).run x).length).map fun σ => (List.range c).map fun t =>
          (List.range ((c2Program P conj c).run x).length).map fun σ' => (List.range c).map fun t' =>
            blkAt ((((outAllProgram P conj c).run x))[o]?.getD []) t t' σ σ' := by
  simp [coreProgram]

end SymPlGH.Evaluation.Odd.Record.JoinProg
