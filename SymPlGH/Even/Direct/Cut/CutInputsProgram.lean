module

public import SymPlGH.Even.Direct.Cut.CutPositionsProgram
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# The keys of the inputs as a program

Lemmas 14.23 and 14.37 (the input oracle of the transports). From the data of the band system and the table
of word nodes, one program lists the keys of the tracking elimination whose origins have a segment at the input
(`insKeysProgram`, `insKeysProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run windowsOf)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB) (tl bw : ℕ)

/-- The data of the reads with no keys of inputs and no carried positions. -/
def readsInOf : Program (CSIn × (List (ℕ × ℕ) × List (ℕ × ℕ))) ReadsIn (prodBitEncoding cSInB (prodBitEncoding PLB PLB))
    readsInB :=
  (projectFirst _ _).fanout (((projectFirst PLB PLB).comp (projectSecond _ _)).fanout
    (((projectSecond PLB PLB).comp (projectSecond _ _)).fanout
      (constant _ (prodBitEncoding (listBitEncoding NB) (listBitEncoding carriedBits)) ([], []))))

/-- **The keys of the inputs as a program**, input `(data, (table of word nodes, table of input words))`: the keys of
the tracking elimination whose origins have a segment at the input. -/
def insKeysProgram : Program (CSIn × (List (ℕ × ℕ) × List (ℕ × ℕ))) (List ℕ) (prodBitEncoding cSInB (prodBitEncoding PLB PLB))
    (listBitEncoding NB) :=
  let z : Program _ RCx (prodBitEncoding cSInB (prodBitEncoding PLB PLB)) rCxB :=
    (rcxProgram railP piecesP listOneP bw).comp readsInOf
  let J := prodBitEncoding keyBits (prodBitEncoding cSInB (prodBitEncoding PLB PLB))
  let o : Program _ KeyOrigin J keyOriginBits := (projectSecond NB keyOriginBits).comp (entProgram keyBits)
  let keep : Program _ Bool J BB := (optionIsSome (readSegBits R)).comp (inputSegOfProgram railP listOneP tl o (inProgram z))
  flatMapWithProgram (xKeys (zX z))
    (ifProgram keep (singleProgram ((projectFirst NB keyOriginBits).comp (entProgram keyBits))) (constant J (listBitEncoding NB) []))

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
  (hL : ∀ l, listOneP.run l = listOne l)

include hrail hP hL in
/-- **The program lists the keys of the tracking elimination whose origins have a segment at the input.** -/
theorem insKeysProgram_run (x : CSIn) (wct iwt : List (ℕ × ℕ)) :
    (insKeysProgram (R := R) railP piecesP listOneP tl bw).run (x, (wct, iwt)) =
      x.2.2.2.1.flatMap fun t => if (inputSegOfC (R := R) railP.run x.1 listOneP.run tl wct iwt t.2).isSome then
        [t.1] else [] := by
  have hz := rcxProgram_run railP piecesP listOneP bw TP hrail hP hL (x, (wct, (iwt, ([], []))))
  have hz' : ((rcxProgram railP piecesP listOneP bw).comp readsInOf).run (x, (wct, iwt)) =
      (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
        ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1))) := by
    rw [Program.comp_run]
    exact hz
  simp only [insKeysProgram, flatMapWithProgram_run, zX_run, xKeys_run, hz']
  refine List.flatMap_congr fun t _ => ?_
  rw [ifProgram_run, Program.comp_run]
  rw [inputSegOfProgram_run railP listOneP tl bw (inProgram ((rcxProgram railP piecesP listOneP bw).comp readsInOf))
    (t, (x, (wct, iwt))) x (cntsS railP.run x.1, lensS x.1) wct iwt
    ((projectSecond NB keyOriginBits).comp (entProgram keyBits)) _
    (by rw [inProgram_run]; exact hz')]
  simp only [Program.comp_run, projectSecond_run, entProgram_run, singleProgram_run, projectFirst_run, constant_run]
  rfl

end SymPlGH.Record.Direct.CutGraph
