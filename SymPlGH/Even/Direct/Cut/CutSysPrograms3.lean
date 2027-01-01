module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms2
public import SymPlGH.Even.Direct.Seed.SeedProgramKit
public import SymPlGH.Even.Direct.Core.CoreReadProgram
public import SymPlGH.Even.Direct.Core.CoreChordSeg

/-!
# The data of the band system of the cut graph and the blocks of the vertices

Lemma 14.23 (the interval calculation from numbers). The band system of the cut graph is computed from
the state and its data: the table of the leaves, the variable offsets and the keys of the tracking elimination, the
circle cuts, the starting ends with their letters and the read lists (`CSIn`). The counts of the letters off the rails
and the lengths of the words of the state are read once (`countsLensProgram`), and the sizes of the blocks of the vertices
follow vertex by vertex (`vsizeProgram`, `sizesProgram`); the first coordinate of a block is the sum of the earlier sizes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB MSB tableB ifProgram ifProgram_run optCase optCase_run kindProgram
  countsProgram countsProgram_run railDecoProgram railDecoProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run takeP takeP_run
  lookupDP lookupDP_run natMulProgram natMulProgram_run exprTokensP exprTokensP_run wordLensProgram wordLensProgram_run sumNP sumNP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run)
open SymPlGH.Record.Direct.SeedKit (flatMapList flatMapList_run)

/-! ## The data -/

/-- The table of the leaves. -/
abbrev LTT := List (ℕ × (ℕ × AccTerm))
/-- The encoding of the table of the leaves. -/
abbrev lTB : BitEncoding LTT := listBitEncoding (prodBitEncoding NB (prodBitEncoding NB accTermBits))
/-- The read lists, vertex by vertex and port by port. -/
abbrev RDT := List (List (List (ℕ × ℕ)))
/-- The encoding of the read lists. -/
abbrev rDB : BitEncoding RDT := listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))
/-- The letters at the starting ends. -/
abbrev SLT := List (Letter × (ℕ × ℕ))
/-- The encoding of the letters at the starting ends. -/
abbrev sLetB : BitEncoding SLT := listBitEncoding (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB))
/-- The encoding of a list of pairs of numbers. -/
abbrev PLB : BitEncoding (List (ℕ × ℕ)) := listBitEncoding (prodBitEncoding NB NB)

/-- **The data of the band system of the cut graph**: the state, the table of the leaves, the variable offsets, the
keys, the circle cuts, the starting ends, their letters and the read lists. -/
abbrev CSIn := MacroState × (LTT × (List (ℕ × ℕ) × (List (ℕ × KeyOrigin) × (List (ℕ × ℕ) × (List CEnd × (SLT × RDT))))))

/-- The encoding of the data of the band system of the cut graph. -/
abbrev cSInB : BitEncoding CSIn :=
  prodBitEncoding MSB (prodBitEncoding lTB (prodBitEncoding PLB (prodBitEncoding (listBitEncoding keyBits)
    (prodBitEncoding PLB (prodBitEncoding (listBitEncoding cEndBits) (prodBitEncoding sLetB rDB))))))

/-- The read list of a port of a vertex. -/
def rdOf (rdT : RDT) (v k : ℕ) : List (ℕ × ℕ) := (rdT.getD v []).getD k []

section Access

variable {I : Type} {eI : BitEncoding I} (x : Program I CSIn eI cSInB)

/-- The state. -/
def xP : Program I MacroState eI MSB := fstK x
/-- The table of the leaves. -/
def xLt : Program I LTT eI lTB := fstK (sndK x)
/-- The variable offsets. -/
def xVoff : Program I (List (ℕ × ℕ)) eI PLB := fstK (sndK (sndK x))
/-- The keys. -/
def xKeys : Program I (List (ℕ × KeyOrigin)) eI (listBitEncoding keyBits) := fstK (sndK (sndK (sndK x)))
/-- The circle cuts. -/
def xCs : Program I (List (ℕ × ℕ)) eI PLB := fstK (sndK (sndK (sndK (sndK x))))
/-- The starting ends. -/
def xSs : Program I (List CEnd) eI (listBitEncoding cEndBits) := fstK (sndK (sndK (sndK (sndK (sndK x)))))
/-- The letters at the starting ends. -/
def xSls : Program I SLT eI sLetB := fstK (sndK (sndK (sndK (sndK (sndK (sndK x))))))
/-- The read lists. -/
def xRd : Program I RDT eI rDB := sndK (sndK (sndK (sndK (sndK (sndK (sndK x))))))
/-- The word program of the state. -/
def xWs : Program I WordProgram eI WPB := (projectFirst _ _).comp ((projectFirst _ _).comp (xP x))
/-- The ribbon table of the state. -/
def xTab : Program I (List (ℕ × ℕ)) eI tableB :=
  (projectFirst tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (xP x)))
/-- The vertices of the state. -/
def xVerts : Program I (List MacroVertex) eI (listBitEncoding macroVertexBits) :=
  (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (xP x)))

/-- Running the program `xP x` on `i` returns `(x.run i).1`. -/
@[simp] theorem xProgram_run (i : I) : (xP x).run i = (x.run i).1 := rfl
/-- Running the program `xLt x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem xLt_run (i : I) : (xLt x).run i = (x.run i).2.1 := rfl
/-- Running the program `xVoff x` on `i` returns `(x.run i).2.2.1`. -/
@[simp] theorem xVoff_run (i : I) : (xVoff x).run i = (x.run i).2.2.1 := rfl
/-- Running the program `xKeys x` on `i` returns `(x.run i).2.2.2.1`. -/
@[simp] theorem xKeys_run (i : I) : (xKeys x).run i = (x.run i).2.2.2.1 := rfl
/-- Running the program `xCs x` on `i` returns `(x.run i).2.2.2.2.1`. -/
@[simp] theorem xCs_run (i : I) : (xCs x).run i = (x.run i).2.2.2.2.1 := rfl
/-- Running the program `xSs x` on `i` returns `(x.run i).2.2.2.2.2.1`. -/
@[simp] theorem xSs_run (i : I) : (xSs x).run i = (x.run i).2.2.2.2.2.1 := rfl
/-- Running the program `xSls x` on `i` returns `(x.run i).2.2.2.2.2.2.1`. -/
@[simp] theorem xSls_run (i : I) : (xSls x).run i = (x.run i).2.2.2.2.2.2.1 := rfl
/-- Running the program `xRd x` on `i` returns `(x.run i).2.2.2.2.2.2.2`. -/
@[simp] theorem xRd_run (i : I) : (xRd x).run i = (x.run i).2.2.2.2.2.2.2 := rfl
/-- Running the program `xWs x` on `i` returns `(x.run i).1.1.1`. -/
@[simp] theorem xWs_run (i : I) : (xWs x).run i = (x.run i).1.1.1 := rfl
/-- Running the program `xTab x` on `i` returns `(x.run i).1.1.2.1`. -/
@[simp] theorem xTab_run (i : I) : (xTab x).run i = (x.run i).1.1.2.1 := rfl
/-- Running the program `xVerts x` on `i` returns `(x.run i).1.1.2.2`. -/
@[simp] theorem xVerts_run (i : I) : (xVerts x).run i = (x.run i).1.1.2.2 := rfl

end Access

/-! ## Small programs on numbers and recipes -/

section Small

variable {I : Type} {eI : BitEncoding I}

/-- The addresses of a recipe. -/
def addrsP (r : Program I Expr eI exprBits) : Program I (List ℕ) eI (listBitEncoding NB) :=
  (flatMapList tokAddrsProgram).comp (exprTokensP.comp r)

/-- Running the program `addrsP r` on `i` returns `(r.run i).addresses`. -/
@[simp] theorem addrsP_run (r : Program I Expr eI exprBits) (i : I) : (addrsP r).run i = (r.run i).addresses := by
  have ht : tokAddrsProgram.run = Token.addrs := funext tokAddrsProgram_run
  simp [addrsP, ht, serialize_addrs]

/-- The sum of the first entries of a list of numbers. -/
def sumTakeProgram (n : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) : Program I ℕ eI NB :=
  sumNP (takeP n l)

/-- Running the program `sumTakeProgram n l` on `i` returns `((l.run i).take (n.run i)).sum`. -/
@[simp] theorem sumTakeProgram_run (n : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (sumTakeProgram n l).run i = ((l.run i).take (n.run i)).sum := by
  simp [sumTakeProgram]

/-- The length of the word of a ribbon, from the lengths and the ribbon table (`portLen`). -/
def ribLenProgram (lens : Program I (List ℕ) eI (listBitEncoding NB)) (tab : Program I (List (ℕ × ℕ)) eI tableB)
    (e : Program I ℕ eI NB) : Program I ℕ eI NB :=
  getDP (lookupDP e tab (natProgram 0)) lens 0

/-- Running the program `ribLenProgram lens tab e` on `i` returns `(lens.run i).getD (((tab.run i).lookup
(e.run i)).getD 0) 0`. -/
@[simp] theorem ribLenProgram_run (lens : Program I (List ℕ) eI (listBitEncoding NB))
    (tab : Program I (List (ℕ × ℕ)) eI tableB) (e : Program I ℕ eI NB) (i : I) :
    (ribLenProgram lens tab e).run i = (lens.run i).getD (((tab.run i).lookup (e.run i)).getD 0) 0 := by
  simp [ribLenProgram]

end Small

/-! ## The counts, the lengths and the sizes of the blocks -/

section Sizes

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- The data with the counts and the lengths. -/
abbrev SA := (List ℕ × List ℕ) × CSIn
/-- The encoding of the data with the counts and the lengths. -/
abbrev SAB : BitEncoding SA := prodBitEncoding (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB)) cSInB

/-- **The counts of the letters off the rails and the lengths of the words**, with the data. -/
def countsLensProgram : Program CSIn SA cSInB SAB :=
  let x : Program CSIn CSIn cSInB cSInB := Program.identity _
  (((countsProgram.comp ((railDecoProgram railP).comp (xWs x))).fanout (wordLensProgram.comp (xWs x)))).fanout x

/-- Running the program `countsLensProgram railP` on `x` returns `((cntsS railP.run x.1, lensS x.1), x)`. -/
@[simp] theorem countsLensProgram_run (x : CSIn) :
    (countsLensProgram railP).run x = ((cntsS railP.run x.1, lensS x.1), x) := by
  simp [countsLensProgram, countsProgram_run, railDecoProgram_run, wordLensProgram_run, cntsS, lensS]

/-- **The size of the block of a vertex as a program**, input `(vertex, data)` (`vsizeC`). -/
def vsizeProgram : Program (MacroVertex × SA) ℕ (prodBitEncoding macroVertexBits SAB) NB :=
  let I0 := prodBitEncoding macroVertexBits SAB
  let v : Program _ MacroVertex I0 macroVertexBits := projectFirst _ _
  let d : Program _ SA I0 SAB := projectSecond _ _
  let cnts : Program _ (List ℕ) I0 (listBitEncoding NB) := fstK (fstK d)
  let lens : Program _ (List ℕ) I0 (listBitEncoding NB) := sndK (fstK d)
  let kinds : Program _ (Option ℕ × Option Expr) I0 _ := kindProgram.comp (fstK v)
  optCase (sndK kinds) (.identity 0)
    (natMulProgram (natProgram 2) (sumNP (mapWithProgram (addrsP (projectFirst exprBits I0))
      (getDP (entProgram NB) (inProgram (cnts.comp (projectSecond exprBits I0))) 0))))
    (sumNP (mapWithProgram (sndK v) (ribLenProgram (inProgram lens) (inProgram (xTab (sndK d))) (fstK (entProgram PB)))))

/-- Running the vertex size program returns the size of the vertex. -/
theorem vsizeProgram_run (v : MacroVertex) (x : CSIn) :
    vsizeProgram.run (v, ((cntsS railP.run x.1, lensS x.1), x)) = vsizeC railP.run x.1 v := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl c =>
      simp [vsizeProgram, optCase_run, kindProgram, twoWaySumProgram_run_inl, vsizeC, ribAddr]
  | inr r =>
      simp [vsizeProgram, optCase_run, kindProgram, twoWaySumProgram_run_inr, vsizeC]

/-- The data with the sizes of the blocks, the counts and the lengths. -/
abbrev SB := (List ℕ × (List ℕ × List ℕ)) × CSIn
/-- The encoding of the data with the sizes of the blocks. -/
abbrev sBB : BitEncoding SB :=
  prodBitEncoding (prodBitEncoding (listBitEncoding NB) (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB)))
    cSInB

/-- **The sizes of the blocks of the vertices**, with the counts, the lengths and the data. -/
def sizesProgram : Program CSIn SB cSInB sBB :=
  let a := countsLensProgram railP
  let sizes : Program CSIn (List ℕ) cSInB (listBitEncoding NB) := mapWithProgram (xVerts (sndK a)) (vsizeProgram.comp
    ((entProgram macroVertexBits).fanout (inProgram a)))
  (sizes.fanout (fstK a)).fanout (sndK a)

/-- Running the program `sizesProgram railP` on `x` returns `((sizesC railP.run x.1, (cntsS railP.run x.1,
lensS x.1)), x)`. -/
theorem sizesProgram_run (x : CSIn) :
    (sizesProgram railP).run x = ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x) := by
  simp only [sizesProgram, Program.fanout_run, mapWithProgram_run, Program.comp_run, entProgram_run, inProgram_run, fstK_run, sndK_run,
    xVerts_run, countsLensProgram_run, vsizeProgram_run, sizesC]

end Sizes

end SymPlGH.Record.Direct.CutGraph
