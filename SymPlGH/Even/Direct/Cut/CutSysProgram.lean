module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms7

/-!
# The band system of the cut graph from its data as one program

Lemma 14.23 (the interval calculation from numbers, in polynomial time). From the state and
its data (`CSIn`) one program computes the band system of the cut graph (`cutSysProgram`): the sizes of the blocks, the table
of the vertices, the pieces of the joins of the owners and across the ribbons with their gaps, the letter swaps with the
circle cuts removed with their gaps, the codes at the steps arriving at the starting ends, and the bands of the pieces.
Its run is the band system from numbers (`cutSysProgram_run`), hence the band system of the cut graph from the starts list and
the read lists whenever the data agree with the state (`cutSysProgram_run_cutSystemOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB CPB cPsB cutAllIvProgram cutAllIvProgram_run withGapsOnProgram withGapsOnProgram_run
  overrideAllProgram overrideAllProgram_run ofCodedProgram ofCodedProgram_run sysBE shiftBy appCP appCP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run sumNP sumNP_run
  flatMapWithProgram flatMapWithProgram_run zipP zipP_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run singleProgram singleProgram_run consP consP_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)

section Program

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- The pieces of the states of kind `true` with their gaps, from the data. -/
def bpsProgram : Program CSIn (List (CPiece CutCode)) cSInB (cPsB cutCodeBits) :=
  let sb := sizesProgram railP
  let sc := (vrecsProgram railP piecesP listOneP).comp sb
  let N : Program CSIn ℕ cSInB NB := sumNP (fstK (fstK sb))
  let joins : Program CSIn (List (CPiece CutCode)) cSInB (cPsB cutCodeBits) :=
    flatMapWithProgram (fstK sc) (fstK (sndK (sndK (entProgram vRecB))))
  (withGapsOnProgram cutCodeBits).comp (((natProgram 0).fanout N).fanout ((N.fanout (constant _ BB true)).fanout
    ((appCP joins (ribbonsP.comp sc)).fanout (constant _ cutCodeBits idCode))))

/-- The pieces of the states of kind `false` with their gaps, from the data. -/
def apsProgram : Program CSIn (List (CPiece CutCode)) cSInB (cPsB cutCodeBits) :=
  let sb := sizesProgram railP
  let sc := (vrecsProgram railP piecesP listOneP).comp sb
  let N : Program CSIn ℕ cSInB NB := sumNP (fstK (fstK sb))
  let swaps : Program CSIn (List (CPiece CutCode)) cSInB (cPsB cutCodeBits) :=
    flatMapWithProgram (fstK sc) (fstK (sndK (sndK (sndK (entProgram vRecB)))))
  let eY := prodBitEncoding (prodBitEncoding NB NB) cSInB
  let y : Program ((ℕ × ℕ) × CSIn) (ℕ × ℕ) eY (prodBitEncoding NB NB) := entProgram _
  let ivs : Program CSIn (List (ℕ × ℕ)) cSInB PLB :=
    flatMapWithProgram (xCs (Program.identity cSInB))
      (consP ((addP (inProgram N) (endOwnProgram railP (inProgram sb) y (constant _ BB false))).fanout (natProgram 1))
        (singleProgram ((addP (inProgram N) (endOwnProgram railP (inProgram sb) y (constant _ BB true))).fanout (natProgram 1))))
  (withGapsOnProgram cutCodeBits).comp ((N.fanout (natMulProgram (natProgram 2) N)).fanout ((N.fanout (constant _ BB false)).fanout
    (((cutAllIvProgram cutCodeBits).comp (swaps.fanout ivs)).fanout (constant _ cutCodeBits idCode))))

/-- The codes at the steps arriving at the starting ends, from the data. -/
def ovrProgram : Program CSIn (List (ℕ × CutCode)) cSInB (listBitEncoding (prodBitEncoding NB cutCodeBits)) :=
  let sb := sizesProgram railP
  let N : Program CSIn ℕ cSInB NB := sumNP (fstK (fstK sb))
  let bps := bpsProgram railP piecesP listOneP
  let aps := apsProgram railP piecesP listOneP
  let x : Program CSIn CSIn cSInB cSInB := Program.identity _
  let eS := prodBitEncoding (prodBitEncoding cEndBits (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB)))
    cSInB
  let sl : Program ((CEnd × (Letter × (ℕ × ℕ))) × CSIn) (CEnd × (Letter × (ℕ × ℕ))) eS _ := entProgram _
  let pos := endPosCP railP (inProgram sb) (fstK sl)
  let code := constCodeProgram (fstK (sndK sl)) (sndK (sndK sl))
  flatMapWithProgram (zipP ((0, false), (0, 0)) (xSs x) (xSls x))
    (consP ((subP (mapAtProgram (inProgram bps) pos) (inProgram N)).fanout code)
      (singleProgram ((addP (inProgram N) (mapAtProgram (inProgram aps) (addP (inProgram N) pos))).fanout code)))

/-- **The band system of the cut graph from its data as a program.** -/
def cutSysProgram : Program CSIn (System CutCode) cSInB (sysBE cutCodeBits) :=
  (ofCodedProgram cutCodeBits).comp ((overrideAllProgram cutCodeBits).comp
    ((appCP (bpsProgram railP piecesP listOneP) (apsProgram railP piecesP listOneP)).fanout (ovrProgram railP piecesP listOneP)))

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
  (hL : ∀ l, listOneP.run l = listOne l)

include hrail hP hL

/-- Running the program `bpsProgram railP piecesP listOneP` on `x` returns `bPiecesC railP.run x.1 TP
x.2.1 x.2.2.1 x.2.2.2.1 (rdOf x.2.2.2.2.2.2.2)`. -/
theorem bpsProgram_run (x : CSIn) :
    (bpsProgram railP piecesP listOneP).run x =
      bPiecesC railP.run x.1 TP x.2.1 x.2.2.1 x.2.2.2.1 (rdOf x.2.2.2.2.2.2.2) := by
  simp only [bpsProgram, Program.comp_run, Program.fanout_run, withGapsOnProgram_run, natProgram_run, sumNP_run, fstK_run,
    sizesProgram_run, vrecsProgram_run railP piecesP listOneP TP hrail hP hL, constant_run, appCP_run, flatMapWithProgram_run,
    entProgram_run, sndK_run, ribbonsP_run]
  rw [vrecs_joins]
  rfl

/-- Running the program `apsProgram railP piecesP listOneP` on `x` returns `aPiecesC railP.run x.1
x.2.2.2.2.1`. -/
theorem apsProgram_run (x : CSIn) :
    (apsProgram railP piecesP listOneP).run x = aPiecesC railP.run x.1 x.2.2.2.2.1 := by
  simp only [apsProgram, Program.comp_run, Program.fanout_run, withGapsOnProgram_run, natProgram_run, natMulProgram_run, sumNP_run, fstK_run,
    sizesProgram_run, vrecsProgram_run railP piecesP listOneP TP hrail hP hL, constant_run, flatMapWithProgram_run, entProgram_run, sndK_run,
    cutAllIvProgram_run, xCs_run, Program.identity_run, consP_run, singleProgram_run, addP_run, inProgram_run]
  rw [vrecs_swaps]
  unfold aPiecesC cutIvsC
  congr 2
  refine List.flatMap_congr fun y _ => ?_
  have hsb : (inProgram (eA := prodBitEncoding NB NB) (sizesProgram railP)).run (y, x) =
      ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x) := by
    rw [inProgram_run, sizesProgram_run]
  rw [endOwnProgram_run railP _ _ _ (y, x) _ x hsb, endOwnProgram_run railP _ _ _ (y, x) _ x hsb]
  simp only [entProgram_run, constant_run]
  rfl

/-- Running the program `ovrProgram railP piecesP listOneP` on `x` returns the value of `startOverridesC`
given in the statement. -/
theorem ovrProgram_run (x : CSIn) :
    (ovrProgram railP piecesP listOneP).run x =
      startOverridesC railP.run x.1 (bPiecesC railP.run x.1 TP x.2.1 x.2.2.1 x.2.2.2.1 (rdOf x.2.2.2.2.2.2.2))
        (aPiecesC railP.run x.1 x.2.2.2.2.1) x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 := by
  unfold ovrProgram startOverridesC
  simp only [flatMapWithProgram_run, zipP_run, xSs_run, xSls_run, Program.identity_run]
  refine List.flatMap_congr fun sl _ => ?_
  have hsb : (inProgram (eA := prodBitEncoding cEndBits (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB)))
      (sizesProgram railP)).run (sl, x) = ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x) := by
    rw [inProgram_run, sizesProgram_run]
  have hpos := endPosCP_run railP _ (fstK (entProgram (prodBitEncoding cEndBits (prodBitEncoding (prodBitEncoding NB BB)
    (prodBitEncoding NB NB))))) (sl, x) x hsb
  simp only [consP_run, singleProgram_run, Program.fanout_run, subP_run, addP_run, mapAtProgram_run, inProgram_run, sumNP_run,
    fstK_run, sizesProgram_run, constCodeProgram_run, sndK_run, entProgram_run, bpsProgram_run railP piecesP listOneP TP hrail hP hL,
    apsProgram_run railP piecesP listOneP TP hrail hP hL, hpos]
  rfl

/-- **The run of the program of the band system of the cut graph**: the band system from numbers. -/
theorem cutSysProgram_run (x : CSIn) :
    (cutSysProgram railP piecesP listOneP).run x =
      cutSystemC railP.run x.1 TP x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        (rdOf x.2.2.2.2.2.2.2) := by
  rw [cutSysProgram, Program.comp_run, Program.comp_run, Program.fanout_run, appCP_run, ofCodedProgram_run, overrideAllProgram_run,
    bpsProgram_run railP piecesP listOneP TP hrail hP hL, apsProgram_run railP piecesP listOneP TP hrail hP hL,
    ovrProgram_run railP piecesP listOneP TP hrail hP hL]
  rfl

/-- **The program of the band system of the cut graph computes the band system from the starts list and the read
lists**, when the data agree with the state: the rails closed under the dual, the variable offsets and the keys those
of the tracking elimination, the circle cuts those of the owners, the table of the leaves agreeing with the expressions
of the leaves, and the letters at the starting ends their decorated letters. -/
theorem cutSysProgram_run_cutSystemOf {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
    {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
    {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} (x : CSIn)
    (hF : PortFacts listOne tsrc x.1) (hRl : RailFacts listOne tsrc railP.run x.1) (hpr : PortsOff railP.run x.1)
    (hseg : ∀ v < x.1.1.2.2.length, ∀ r, (vertexAt x.1 v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt x.1 (Dd.raOf x.1 a)).length = (x.1.1.1.word a).length)
    (hrd : ReadsList NT Dd x.1 (rdOf x.2.2.2.2.2.2.2))
    (hss : StartsList NT Dd railP.run listOne tsrc x.1 x.2.2.2.2.2.1)
    (hsls : x.2.2.2.2.2.2.1 = x.2.2.2.2.2.1.map fun s => ((endLetter Dd x.1 s).1, (endLetter Dd x.1 s).2.1))
    (hleaf : ∀ v < x.1.1.2.2.length, ∀ r, (vertexAt x.1 v).1 = .inr r → ∀ e ∈ leavesOf r, leafL x.2.1 e =
      (nVC NT (Dd.words x.1) (Dd.raOf x.1) (Dd.cutsAt x.1) e, rtC NT (Dd.words x.1) (Dd.raOf x.1) (Dd.cutsAt x.1) e))
    (hvoff : x.2.2.1 = (finalKt X NT T Dd hpos transportLabel coreOf railP.run x.1).2.2.2.2)
    (hkeys : x.2.2.2.1 = (finalKt X NT T Dd hpos transportLabel coreOf railP.run x.1).2.2.1)
    (hcs : x.2.2.2.2.1 = circleCuts listOne tsrc railP.run x.1) :
    (cutSysProgram railP piecesP listOneP).run x =
      cutSystemOf X NT T Dd hpos transportLabel coreOf railP.run listOne tsrc x.1 TP x.2.2.2.2.2.1
        (rdOf x.2.2.2.2.2.2.2) := by
  rw [cutSysProgram_run railP piecesP listOneP TP hrail hP hL,
    cutSystemOf_eqC hrail hF hRl hpr hseg hrd hss hsls hleaf hvoff hkeys hcs]

end Program

end SymPlGH.Record.Direct.CutGraph
