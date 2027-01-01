module

public import SymPlGH.Algorithm.Bands.CodedPieces
public import SymPlGH.Even.Direct.JoinFoldProgram
public import SymPlGH.Even.Direct.RunStepProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Coded pieces as programs

See Section 14. The operations on the coded
pieces of a band system are structured programs: the fields of a piece and a piece from its fields (`cpD`, …, `mkCP`),
the parts of a piece before and from a coordinate (`partBeforeProgram`, `partFromProgram`), a piece with an interval removed
(`cutOutIvProgram`), a piece split at a coordinate of its domain with a new code there (`splitAtP`), and a piece cut where its
domain or its image crosses a coordinate (`cutDomAtProgram`, `cutImgAtProgram`), each with its run the operation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record.EvenProg (subP subP_run addP addP_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)

section Pieces

variable {B : Type} (eB : BitEncoding B)

/-- The encoding of a coded piece: its piece and its code. -/
abbrev CPB : BitEncoding (CPiece B) := prodBitEncoding PieceB eB

/-- The encoding of a list of coded pieces. -/
abbrev cPsB : BitEncoding (List (CPiece B)) := listBitEncoding (CPB eB)

variable {I : Type} {eI : BitEncoding I} {eB}

/-- The start of the domain of a coded piece. -/
abbrev cpD (q : Program I (CPiece B) eI (CPB eB)) : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectFirst PieceB eB).comp q)

/-- The start of the image of a coded piece. -/
abbrev cpI (q : Program I (CPiece B) eI (CPB eB)) : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectFirst PieceB eB).comp q))

/-- The length of a coded piece. -/
abbrev cpL (q : Program I (CPiece B) eI (CPB eB)) : Program I ℕ eI NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectFirst PieceB eB).comp q)))

/-- The order of a coded piece. -/
abbrev cpR (q : Program I (CPiece B) eI (CPB eB)) : Program I Bool eI BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectFirst PieceB eB).comp q)))

/-- The code of a coded piece. -/
abbrev cpC (q : Program I (CPiece B) eI (CPB eB)) : Program I B eI eB := (projectSecond PieceB eB).comp q

/-- Running the program `cpD q` on `i` returns `(q.run i).1.1`. -/
@[simp] theorem cpD_run (q : Program I (CPiece B) eI (CPB eB)) (i : I) : (cpD q).run i = (q.run i).1.1 := rfl
/-- Running the program `cpI q` on `i` returns `(q.run i).1.2.1`. -/
@[simp] theorem cpI_run (q : Program I (CPiece B) eI (CPB eB)) (i : I) : (cpI q).run i = (q.run i).1.2.1 := rfl
/-- Running the program `cpL q` on `i` returns `(q.run i).1.2.2.1`. -/
@[simp] theorem cpL_run (q : Program I (CPiece B) eI (CPB eB)) (i : I) : (cpL q).run i = (q.run i).1.2.2.1 := rfl
/-- Running the program `cpR q` on `i` returns `(q.run i).1.2.2.2`. -/
@[simp] theorem cpR_run (q : Program I (CPiece B) eI (CPB eB)) (i : I) : (cpR q).run i = (q.run i).1.2.2.2 := rfl
/-- Running the program `cpC q` on `i` returns `(q.run i).2`. -/
@[simp] theorem cpC_run (q : Program I (CPiece B) eI (CPB eB)) (i : I) : (cpC q).run i = (q.run i).2 := rfl

/-- **A coded piece from its fields.** -/
def mkCP (d j l : Program I ℕ eI NB) (r : Program I Bool eI BB) (c : Program I B eI eB) :
    Program I (CPiece B) eI (CPB eB) :=
  (d.fanout (j.fanout (l.fanout r))).fanout c

/-- Running the program `mkCP d j l r c` on `i` returns `((d.run i, j.run i, l.run i, r.run i),
c.run i)`. -/
@[simp] theorem mkCP_run (d j l : Program I ℕ eI NB) (r : Program I Bool eI BB) (c : Program I B eI eB) (i : I) :
    (mkCP d j l r c).run i = ((d.run i, j.run i, l.run i, r.run i), c.run i) := rfl

/-- **The part of a coded piece before a coordinate** (`partBefore`). -/
def partBeforeProgram (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) : Program I (CPiece B) eI (CPB eB) :=
  mkCP (cpD q) (ifProgram (cpR q) (subP (addP (cpI q) (cpL q)) (subP z (cpD q))) (cpI q)) (subP z (cpD q)) (cpR q) (cpC q)

/-- Running the program `partBeforeProgram z q` on `i` returns `partBefore (z.run i) (q.run i)`. -/
@[simp] theorem partBeforeProgram_run (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) (i : I) :
    (partBeforeProgram z q).run i = partBefore (z.run i) (q.run i) := by
  simp only [partBeforeProgram, mkCP_run, ifProgram_run, subP_run, addP_run, cpD_run, cpI_run, cpL_run, cpR_run, cpC_run,
    partBefore]

/-- **The part of a coded piece from a coordinate on** (`partFrom`). -/
def partFromProgram (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) : Program I (CPiece B) eI (CPB eB) :=
  mkCP z (ifProgram (cpR q) (cpI q) (addP (cpI q) (subP z (cpD q)))) (subP (addP (cpD q) (cpL q)) z) (cpR q) (cpC q)

/-- Running the program `partFromProgram z q` on `i` returns `partFrom (z.run i) (q.run i)`. -/
@[simp] theorem partFromProgram_run (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) (i : I) :
    (partFromProgram z q).run i = partFrom (z.run i) (q.run i) := by
  simp only [partFromProgram, mkCP_run, ifProgram_run, subP_run, addP_run, cpD_run, cpI_run, cpL_run, cpR_run, cpC_run,
    partFrom]

/-- The empty list of coded pieces. -/
def nilCP : Program I (List (CPiece B)) eI (cPsB eB) := constant eI (cPsB eB) []

/-- The program `nilCP` returns the empty list. -/
@[simp] theorem nilCP_run (i : I) : (nilCP (eB := eB) (eI := eI)).run i = [] := rfl

/-- A list of one coded piece. -/
def singleCP (q : Program I (CPiece B) eI (CPB eB)) : Program I (List (CPiece B)) eI (cPsB eB) :=
  (singletonFramedList (CPB eB)).comp q

/-- Running the program `singleCP q` on `i` returns `[q.run i]`. -/
@[simp] theorem singleCP_run (q : Program I (CPiece B) eI (CPB eB)) (i : I) : (singleCP q).run i = [q.run i] := by
  simp [singleCP]

/-- Two lists of coded pieces one after the other. -/
def appCP (x y : Program I (List (CPiece B)) eI (cPsB eB)) : Program I (List (CPiece B)) eI (cPsB eB) :=
  (appendFramedList (CPB eB)).comp (x.fanout y)

/-- Running the program `appCP x y` on `i` returns `x.run i ++ y.run i`. -/
@[simp] theorem appCP_run (x y : Program I (List (CPiece B)) eI (cPsB eB)) (i : I) :
    (appCP x y).run i = x.run i ++ y.run i := by
  simp [appCP]

/-- The start of an interval. -/
abbrev ivA (dv : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) : Program I ℕ eI NB := (projectFirst NB NB).comp dv

/-- The length of an interval. -/
abbrev ivL (dv : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) : Program I ℕ eI NB := (projectSecond NB NB).comp dv

/-- **A coded piece with an interval removed** (`cutOutIv`). -/
def cutOutIvProgram (dv : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (q : Program I (CPiece B) eI (CPB eB)) :
    Program I (List (CPiece B)) eI (cPsB eB) :=
  let a : Program I ℕ eI NB := ivA dv
  let l : Program I ℕ eI NB := ivL dv
  let e : Program I ℕ eI NB := addP (cpD q) (cpL q)
  let keep : Program I Bool eI BB := orP (leP (addP a l) (cpD q)) (orP (leP e a) (eqP l (constant eI NB 0)))
  let before : Program I (List (CPiece B)) eI (cPsB eB) := ifProgram (ltP (cpD q) a) (singleCP (partBeforeProgram a q)) nilCP
  let after : Program I (List (CPiece B)) eI (cPsB eB) :=
    ifProgram (ltP (addP a l) e) (singleCP (partFromProgram (addP a l) q)) nilCP
  ifProgram keep (singleCP q) (appCP before after)

/-- Running the program `cutOutIvProgram dv q` on `i` returns `cutOutIv (dv.run i) (q.run i)`. -/
@[simp] theorem cutOutIvProgram_run (dv : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB))
    (q : Program I (CPiece B) eI (CPB eB)) (i : I) :
    (cutOutIvProgram dv q).run i = cutOutIv (dv.run i) (q.run i) := by
  simp only [cutOutIvProgram, ifProgram_run, orP_run, leP_run, eqP_run, ltP_run, addP_run, constant_run, singleCP_run,
    appCP_run, partBeforeProgram_run, partFromProgram_run, nilCP_run, Program.comp_run, projectFirst_run, projectSecond_run]
  unfold cutOutIv
  by_cases h1 : (dv.run i).1 + (dv.run i).2 ≤ (q.run i).1.1 <;>
    by_cases h2 : (q.run i).1.1 + (q.run i).1.2.2.1 ≤ (dv.run i).1 <;> by_cases h3 : (dv.run i).2 = 0 <;>
    by_cases h4 : (q.run i).1.1 < (dv.run i).1 <;>
    by_cases h5 : (dv.run i).1 + (dv.run i).2 < (q.run i).1.1 + (q.run i).1.2.2.1 <;> simp [h1, h2, h3, h4, h5]

/-- **A coded piece split at a coordinate of its domain** (`splitAt`), input the coordinate, the new code and the
piece. -/
def splitAtP (z : Program I ℕ eI NB) (c : Program I B eI eB) (q : Program I (CPiece B) eI (CPB eB)) :
    Program I (List (CPiece B)) eI (cPsB eB) :=
  let e : Program I ℕ eI NB := addP (cpD q) (cpL q)
  let inside : Program I Bool eI BB := andP (leP (cpD q) z) (ltP z e)
  let left : Program I (List (CPiece B)) eI (cPsB eB) := ifProgram (ltP (cpD q) z) (singleCP (partBeforeProgram z q)) nilCP
  let img : Program I ℕ eI NB := addP (cpI q)
    (ifProgram (cpR q) (subP (subP (cpL q) (constant eI NB 1)) (subP z (cpD q))) (subP z (cpD q)))
  let mid : Program I (CPiece B) eI (CPB eB) :=
    mkCP z (ifProgram inside img (constant eI NB 0)) (constant eI NB 1) (constant eI BB false) c
  let z1 : Program I ℕ eI NB := addP z (constant eI NB 1)
  let right : Program I (CPiece B) eI (CPB eB) :=
    mkCP z1 (ifProgram (cpR q) (cpI q) (addP (addP (cpI q) (subP z (cpD q))) (constant eI NB 1))) (subP e z1) (cpR q)
      (cpC q)
  ifProgram inside (appCP (appCP left (singleCP mid)) (ifProgram (ltP z1 e) (singleCP right) nilCP)) (singleCP q)

/-- Running the program `splitAtP z c q` on `i` returns `splitAt (z.run i) (c.run i) (q.run i)`. -/
@[simp] theorem splitAtP_run (z : Program I ℕ eI NB) (c : Program I B eI eB) (q : Program I (CPiece B) eI (CPB eB))
    (i : I) : (splitAtP z c q).run i = splitAt (z.run i) (c.run i) (q.run i) := by
  simp only [splitAtP, ifProgram_run, andP_run, leP_run, ltP_run, addP_run, subP_run, constant_run, singleCP_run,
    appCP_run, partBeforeProgram_run, nilCP_run, mkCP_run, cpD_run, cpI_run, cpL_run, cpR_run, cpC_run]
  unfold splitAt splitLeft splitMid splitRight partBefore pieceAt
  by_cases h1 : (q.run i).1.1 ≤ z.run i <;> by_cases h2 : z.run i < (q.run i).1.1 + (q.run i).1.2.2.1 <;>
    by_cases h3 : (q.run i).1.1 < z.run i <;> by_cases h4 : z.run i + 1 < (q.run i).1.1 + (q.run i).1.2.2.1 <;>
    cases hr : (q.run i).1.2.2.2 <;> simp [h1, h2, h3, h4]

/-- **A coded piece cut where its domain crosses a coordinate** (`cutDomAt`). -/
def cutDomAtProgram (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) :
    Program I (List (CPiece B)) eI (cPsB eB) :=
  ifProgram (andP (ltP (cpD q) z) (ltP z (addP (cpD q) (cpL q))))
    (appCP (singleCP (partBeforeProgram z q)) (singleCP (partFromProgram z q))) (singleCP q)

/-- Running the program `cutDomAtProgram z q` on `i` returns `cutDomAt (z.run i) (q.run i)`. -/
@[simp] theorem cutDomAtProgram_run (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) (i : I) :
    (cutDomAtProgram z q).run i = cutDomAt (z.run i) (q.run i) := by
  simp only [cutDomAtProgram, ifProgram_run, andP_run, ltP_run, addP_run, singleCP_run, appCP_run, partBeforeProgram_run, partFromProgram_run,
    cpD_run, cpL_run, List.singleton_append]
  unfold cutDomAt
  by_cases h1 : (q.run i).1.1 < z.run i <;> by_cases h2 : z.run i < (q.run i).1.1 + (q.run i).1.2.2.1 <;>
    simp [h1, h2]

/-- **A coded piece cut where its image crosses a coordinate** (`cutImgAt`). -/
def cutImgAtProgram (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) :
    Program I (List (CPiece B)) eI (cPsB eB) :=
  let sp : Program I ℕ eI NB :=
    ifProgram (cpR q) (addP (cpD q) (subP (addP (cpI q) (cpL q)) z)) (addP (cpD q) (subP z (cpI q)))
  ifProgram (andP (ltP (cpI q) z) (ltP z (addP (cpI q) (cpL q)))) (cutDomAtProgram sp q) (singleCP q)

/-- Running the program `cutImgAtProgram z q` on `i` returns `cutImgAt (z.run i) (q.run i)`. -/
@[simp] theorem cutImgAtProgram_run (z : Program I ℕ eI NB) (q : Program I (CPiece B) eI (CPB eB)) (i : I) :
    (cutImgAtProgram z q).run i = cutImgAt (z.run i) (q.run i) := by
  simp only [cutImgAtProgram, ifProgram_run, andP_run, ltP_run, addP_run, subP_run, singleCP_run, cutDomAtProgram_run, cpD_run, cpI_run,
    cpL_run, cpR_run]
  unfold cutImgAt imgSplitPoint
  by_cases h1 : (q.run i).1.2.1 < z.run i <;> by_cases h2 : z.run i < (q.run i).1.2.1 + (q.run i).1.2.2.1 <;>
    cases hr : (q.run i).1.2.2.2 <;> simp [h1, h2]

end Pieces

end SymPlGH.Record.Direct.CompileProg
