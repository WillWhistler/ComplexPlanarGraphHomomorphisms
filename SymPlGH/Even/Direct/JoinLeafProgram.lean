module

public import SymPlGH.Even.Direct.JoinFoldProgram
public import SymPlGH.Even.Direct.Replay.ReplayRespellProgram
public import SymPlGH.Even.Direct.TrackElimMoves

/-!
# The pieces of the joins of a recipe as a program

Lemma 14.34 (the interval calculation on the doubled ends). The context of the
fold over the tokens of a recipe is one pass over the word program and the recipe: the program with the off-rail
labels, the lengths and the counts of the letters off the rails of the words, the addresses of the recipe and the
number of its letters off the rails (`jctxProgram`). The data of a leaf are read off the context: the numbers of the
letters off the rails before a place (`cRbProgram`), the clipped pieces of a table carried to the numbers of the ends
(`clipPieceProgram`, `corrCP`, `tablePieceEndsCP`), and the runs of a leaf (`leafCProgram`). With the fold over the tokens
the pieces of the joins of a recipe are a program (`joinPiecesProgram`), for every program of the pieces of the tables
of list `1` (`joinPiecesProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.JoinProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB LNB WPB ifProgram ifProgram_run prefOffProgram prefOffProgram_run countsProgram
  countsProgram_run railDecoProgram railDecoProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run singleProgram singleProgram_run consP
  consP_run isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.CoreProg (minP minP_run natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  takeP takeP_run idxOfProgram idxOfProgram_run flatMapWithProgram flatMapWithProgram_run exprTokensP exprTokensP_run wordLensProgram wordLensProgram_run
  TokB)
open SymPlGH.Record.Direct.SeedKit (flatMapList flatMapList_run)

/-- The encoding of the context of the fold. -/
abbrev jCtxB : BitEncoding JCtx :=
  prodBitEncoding decoProgramBits (prodBitEncoding LNB (prodBitEncoding LNB (prodBitEncoding LNB NB)))

/-! ## The context read in a program -/

section CtxOps

variable {I : Type} {eI : BitEncoding I} (c : Program I JCtx eI jCtxB)

/-- The program with the off-rail labels of a context. -/
def cDeco : Program I DecoProgram eI decoProgramBits := (projectFirst _ _).comp c
/-- The lengths of the words of a context. -/
def cLens : Program I (List ℕ) eI LNB := (projectFirst _ _).comp ((projectSecond _ _).comp c)
/-- The counts of the letters off the rails of a context. -/
def cCnts : Program I (List ℕ) eI LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c))
/-- The addresses of a context. -/
def cAddrs : Program I (List ℕ) eI LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c)))
/-- The number of letters off the rails of a context. -/
def cNret : Program I ℕ eI NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c)))

/-- Running the program `cDeco c` on `i` returns `(c.run i).1`. -/
@[simp] theorem cDeco_run (i : I) : (cDeco c).run i = (c.run i).1 := by simp [cDeco]
/-- Running the program `cLens c` on `i` returns `(c.run i).2.1`. -/
@[simp] theorem cLens_run (i : I) : (cLens c).run i = (c.run i).2.1 := by simp [cLens]
/-- Running the program `cCnts c` on `i` returns `(c.run i).2.2.1`. -/
@[simp] theorem cCnts_run (i : I) : (cCnts c).run i = (c.run i).2.2.1 := by simp [cCnts]
/-- Running the program `cAddrs c` on `i` returns `(c.run i).2.2.2.1`. -/
@[simp] theorem cAddrs_run (i : I) : (cAddrs c).run i = (c.run i).2.2.2.1 := by simp [cAddrs]
/-- Running the program `cNret c` on `i` returns `(c.run i).nret`. -/
@[simp] theorem cNret_run (i : I) : (cNret c).run i = (c.run i).nret := by simp [cNret, JCtx.nret]

/-- The number of letters off the rails in the words before the first occurrence of an address (`JCtx.base`). -/
def cBaseProgram (w : Program I ℕ eI NB) : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram (takeP (idxOfProgram w (cAddrs c)) (cAddrs c)) (getDP (entProgram NB) (inProgram (cCnts c)) 0))

/-- Running the program `cBaseProgram c w` on `i` returns `(c.run i).base (w.run i)`. -/
@[simp] theorem cBaseProgram_run (w : Program I ℕ eI NB) (i : I) : (cBaseProgram c w).run i = (c.run i).base (w.run i) := by
  simp [cBaseProgram, JCtx.base]

/-- The number of letters off the rails before a place (`JCtx.rb`). -/
def cRbProgram (w j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  addP (cBaseProgram c w) (prefOffProgram.comp ((cDeco c).fanout (w.fanout j)))

/-- Running the program `cRbProgram c w j` on `i` returns `(c.run i).rb (w.run i) (j.run i)`. -/
@[simp] theorem cRbProgram_run (w j : Program I ℕ eI NB) (i : I) : (cRbProgram c w j).run i = (c.run i).rb (w.run i) (j.run i) :=
  by simp [cRbProgram, JCtx.rb, prefOffProgram_run]

/-- The number of letters off the rails of a word (`JCtx.cnt`). -/
def cCntProgram (w : Program I ℕ eI NB) : Program I ℕ eI NB := getDP w (cCnts c) 0

/-- Running the program `cCntProgram c w` on `i` returns `(c.run i).cnt (w.run i)`. -/
@[simp] theorem cCntProgram_run (w : Program I ℕ eI NB) (i : I) : (cCntProgram c w).run i = (c.run i).cnt (w.run i) := by
  simp [cCntProgram, JCtx.cnt]

/-- The length of a word (`JCtx.len`). -/
def cLenProgram (w : Program I ℕ eI NB) : Program I ℕ eI NB := getDP w (cLens c) 0

/-- Running the program `cLenProgram c w` on `i` returns `(c.run i).len (w.run i)`. -/
@[simp] theorem cLenProgram_run (w : Program I ℕ eI NB) (i : I) : (cLenProgram c w).run i = (c.run i).len (w.run i) := by
  simp [cLenProgram, JCtx.len]

end CtxOps

/-! ## Pieces -/

section PieceOps

variable {I : Type} {eI : BitEncoding I}

/-- The start of a piece. -/
def pFst (p : Program I Piece eI PieceB) : Program I ℕ eI NB := (projectFirst _ _).comp p
/-- The start of the values of a piece. -/
def pSnd (p : Program I Piece eI PieceB) : Program I ℕ eI NB := (projectFirst _ _).comp ((projectSecond _ _).comp p)
/-- The length of a piece. -/
def pLen (p : Program I Piece eI PieceB) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp p))
/-- The direction of a piece. -/
def pRev (p : Program I Piece eI PieceB) : Program I Bool eI BB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp p))
/-- A piece from its four entries. -/
def mkPieceProgram (a b l : Program I ℕ eI NB) (rv : Program I Bool eI BB) : Program I Piece eI PieceB :=
  a.fanout (b.fanout (l.fanout rv))

/-- Running the program `pFst p` on `i` returns `(p.run i).1`. -/
@[simp] theorem pFst_run (p : Program I Piece eI PieceB) (i : I) : (pFst p).run i = (p.run i).1 := by simp [pFst]
/-- Running the program `pSnd p` on `i` returns `(p.run i).2.1`. -/
@[simp] theorem pSnd_run (p : Program I Piece eI PieceB) (i : I) : (pSnd p).run i = (p.run i).2.1 := by simp [pSnd]
/-- Running the program `pLen p` on `i` returns `(p.run i).2.2.1`. -/
@[simp] theorem pLen_run (p : Program I Piece eI PieceB) (i : I) : (pLen p).run i = (p.run i).2.2.1 := by
  simp [pLen]
/-- Running the program `pRev p` on `i` returns `(p.run i).2.2.2`. -/
@[simp] theorem pRev_run (p : Program I Piece eI PieceB) (i : I) : (pRev p).run i = (p.run i).2.2.2 := by
  simp [pRev]
/-- Running the program `mkPieceProgram a b l rv` on `i` returns `(a.run i, b.run i, l.run i, rv.run i)`. -/
@[simp] theorem mkPieceProgram_run (a b l : Program I ℕ eI NB) (rv : Program I Bool eI BB) (i : I) :
    (mkPieceProgram a b l rv).run i = (a.run i, b.run i, l.run i, rv.run i) := by simp [mkPieceProgram]

/-- **The part of a piece with domain below `m` and values in `[lo, hi)`** (`clipPiece`). -/
def clipPieceProgram (m lo hi : Program I ℕ eI NB) (p : Program I Piece eI PieceB) : Program I Piece eI PieceB :=
  let e : Program I ℕ eI NB := addP (pSnd p) (pLen p)
  let top : Program I ℕ eI NB := addP (pFst p) (pLen p)
  ifProgram (pRev p)
    (mkPieceProgram (addP (pFst p) (subP e hi)) (subP e (subP (minP (minP top m) (addP (pFst p) (subP e lo))) (pFst p)))
      (subP (minP (minP top m) (addP (pFst p) (subP e lo))) (addP (pFst p) (subP e hi))) (constant _ BB true))
    (mkPieceProgram (addP (pFst p) (subP lo (pSnd p))) (addP (pSnd p) (subP lo (pSnd p)))
      (subP (minP (minP top m) (addP (pFst p) (subP hi (pSnd p)))) (addP (pFst p) (subP lo (pSnd p))))
      (constant _ BB false))

/-- Running the program `clipPieceProgram m lo hi p` on `i` returns `clipPiece (m.run i) (lo.run i)
(hi.run i) (p.run i)`. -/
@[simp] theorem clipPieceProgram_run (m lo hi : Program I ℕ eI NB) (p : Program I Piece eI PieceB) (i : I) :
    (clipPieceProgram m lo hi p).run i = clipPiece (m.run i) (lo.run i) (hi.run i) (p.run i) := by
  simp only [clipPieceProgram, ifProgram_run, mkPieceProgram_run, addP_run, subP_run, minP_run, pFst_run, pSnd_run, pLen_run, pRev_run,
    constant_run]
  unfold clipPiece
  generalize p.run i = q
  obtain ⟨a, b, L, rv⟩ := q
  cases rv <;> rfl

variable (c : Program I JCtx eI jCtxB)

/-- **The piece of two corresponding intervals of words, from a context** (`corrC`). -/
def corrCP (X Y t s a b L : Program I ℕ eI NB) (rv : Program I Bool eI BB) : Program I Piece eI PieceB :=
  mkPieceProgram (addP X (cRbProgram c t a)) (addP Y (cRbProgram c s b)) (subP (cRbProgram c t (addP a L)) (cRbProgram c t a)) rv

/-- Running the program `corrCP c X Y t s a b L rv` on `i` returns the value of `corrC` given in the
statement. -/
@[simp] theorem corrCP_run (X Y t s a b L : Program I ℕ eI NB) (rv : Program I Bool eI BB) (i : I) :
    (corrCP c X Y t s a b L rv).run i =
      corrC (c.run i) (X.run i) (Y.run i) (t.run i) (s.run i) (a.run i) (b.run i) (L.run i) (rv.run i) := by
  simp [corrCP, corrC]

/-- **The pieces on the ends of a piece of a table, from a context** (`tablePieceEndsC`). -/
def tablePieceEndsCP (s t : Program I ℕ eI NB) (p : Program I Piece eI PieceB) :
    Program I (List Piece) eI (listBitEncoding PieceB) :=
  let ic := clipPieceProgram (cLenProgram c t) (natProgram 0) (cLenProgram c s) p
  let oc := clipPieceProgram (cLenProgram c t) (cLenProgram c s) (addP (cLenProgram c s) (cLenProgram c t)) p
  consP (corrCP c (natProgram 0) (cNret c) t s (pFst ic) (pSnd ic) (pLen ic) (pRev ic))
    (consP (corrCP c (cNret c) (natProgram 0) s t (pSnd ic) (pFst ic) (pLen ic) (pRev ic))
      (singleProgram (corrCP c (natProgram 0) (natProgram 0) t t (pFst oc) (subP (pSnd oc) (cLenProgram c s)) (pLen oc) (pRev oc))))

/-- Running the program `tablePieceEndsCP c s t p` on `i` returns `tablePieceEndsC (c.run i) (s.run
i) (t.run i) (p.run i)`. -/
@[simp] theorem tablePieceEndsCP_run (s t : Program I ℕ eI NB) (p : Program I Piece eI PieceB) (i : I) :
    (tablePieceEndsCP c s t p).run i = tablePieceEndsC (c.run i) (s.run i) (t.run i) (p.run i) := by
  simp [tablePieceEndsCP, tablePieceEndsC]

end PieceOps

/-! ## The leaves and the context -/

section Leaf

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding PieceB)) (listOneP : Program ℕ Bool NB BB)

/-- **The data of the leaf of a token, from a context**, input `(token, context)` (`leafC`). -/
def leafCProgram : Program (Token × JCtx) JTriple (prodBitEncoding tokenBits jCtxB) jTB :=
  let I := prodBitEncoding tokenBits jCtxB
  let t : Program _ Token I tokenBits := projectFirst _ _
  let c : Program _ JCtx I jCtxB := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp t
  let a : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  let b : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let d : Program _ ℕ I NB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let run1 (w X : Program _ ℕ I NB) (rv : Bool) : Program _ Run I runB :=
    (addP X (cRbProgram c w (natProgram 0))).fanout ((cCntProgram c w).fanout (constant I BB rv))
  let noR : Program _ (List Run) I (listBitEncoding runB) := constant I _ []
  let noP : Program _ (List Piece) I (listBitEncoding PieceB) := constant I _ []
  let tab : Program _ (List Piece) I (listBitEncoding PieceB) :=
    flatMapWithProgram (piecesP.comp (a.fanout ((cLenProgram c b).fanout (cLenProgram c d))))
      (tablePieceEndsCP (inProgram c) (inProgram b) (inProgram d) (entProgram PieceB))
  ifProgram (isNatProgram tag 0)
    ((singleProgram (run1 b (natProgram 0) false)).fanout ((singleProgram (run1 d (cNret c) false)).fanout
      (ifProgram (listOneP.comp a) tab noP)))
    (ifProgram (isNatProgram tag 1) ((singleProgram (run1 a (natProgram 0) false)).fanout ((singleProgram (run1 a (cNret c) false)).fanout noP))
      (ifProgram (isNatProgram tag 2) (noR.fanout ((consP (run1 a (cNret c) false) (singleProgram (run1 a (natProgram 0) true))).fanout noP))
        ((consP (run1 a (cNret c) true) (singleProgram (run1 a (natProgram 0) false))).fanout (noR.fanout noP))))

/-- Running the program `leafCProgram piecesP listOneP` on `(t, c)` returns `leafC (fun l n m =>
piecesP.run (l, (n, m))) listOneP.run c t`. -/
theorem leafCProgram_run (t : Token) (c : JCtx) :
    (leafCProgram piecesP listOneP).run (t, c) =
      leafC (fun l n m => piecesP.run (l, (n, m))) listOneP.run c t := by
  obtain ⟨k, a, b, d⟩ := t
  unfold leafC
  rcases k with _ | _ | _ | k
  · simp [leafCProgram]
  · simp [leafCProgram]
  · simp [leafCProgram]
  · simp [leafCProgram, show k + 3 ≠ 2 by omega]

end Leaf

section Ctx

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- **The context of a recipe as a program**, input `(word program, recipe)` (`ctxOf`). -/
def jctxProgram : Program (WordProgram × Expr) JCtx (prodBitEncoding WPB exprBits) jCtxB :=
  let I := prodBitEncoding WPB exprBits
  let ws : Program _ WordProgram I WPB := projectFirst _ _
  let r : Program _ Expr I exprBits := projectSecond _ _
  let dp : Program _ DecoProgram I decoProgramBits := (railDecoProgram railP).comp ws
  let cnts : Program _ (List ℕ) I LNB := countsProgram.comp dp
  let addrs : Program _ (List ℕ) I LNB := (flatMapList tokAddrsProgram).comp (exprTokensP.comp r)
  dp.fanout ((wordLensProgram.comp ws).fanout (cnts.fanout (addrs.fanout
    (naturalListSum.comp (mapWithProgram addrs (getDP (entProgram NB) (inProgram cnts) 0))))))

/-- Running the program `jctxProgram railP` on `(ws, r0)` returns `ctxOf railP.run ws r0`. -/
theorem jctxProgram_run (ws : WordProgram) (r0 : Expr) : (jctxProgram railP).run (ws, r0) = ctxOf railP.run ws r0 := by
  have ht : tokAddrsProgram.run = Token.addrs := funext tokAddrsProgram_run
  simp [jctxProgram, ctxOf, railDecoProgram_run, countsProgram_run, wordLensProgram_run, ht, serialize_addrs]

end Ctx

/-! ## The pieces of the joins -/

section Join

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- **The pieces of the joins of a recipe as a program**, input `(word program, recipe)`. -/
def joinPiecesProgram : Program (WordProgram × Expr) (List Piece) (prodBitEncoding WPB exprBits)
    (listBitEncoding PieceB) :=
  let I := prodBitEncoding WPB exprBits
  let toks : Program _ (List Token) I TokB := exprTokensP.comp (projectSecond _ _)
  let es : Program _ (List (Token × JCtx)) I (listBitEncoding (prodBitEncoding tokenBits jCtxB)) :=
    (attachRetainedToFramedList tokenBits jCtxB).comp (toks.fanout (jctxProgram railP))
  let st : Program _ (List JTriple) I (listBitEncoding jTB) :=
    (jfoldProgram (leafCProgram piecesP listOneP)).comp ((constant I (listBitEncoding jTB) []).fanout es)
  jPcs (getDP (natProgram 0) st ([], [], []))

/-- The entry at zero with default is the head with default. -/
alias getD_zero_eq_headD := SymPlGH.Record.Direct.CutGraph.getD_zero_eq_headD

/-- **The run of the program of the pieces of the joins**: the pieces of the joins of the recipe, the rails closed
under the dual and the pieces of the tables read by `piecesP`. -/
theorem joinPiecesProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (ws : WordProgram) (r0 : Expr) :
    (joinPiecesProgram railP piecesP listOneP).run (ws, r0) = Expr.joinPieces ws railP.run TP r0 r0 := by
  simp only [joinPiecesProgram, jPcs_run, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    projectSecond_run, exprTokensP_run, attachRetainedToFramedList_run, jctxProgram_run, jfoldProgram_run]
  rw [foldl_jstepE_map, joinPieces_eq_foldC TP r0 hrail, getD_zero_eq_headD]
  have hpieces : (fun l n m => piecesP.run (l, (n, m))) = TP.pieces := by
    funext l n m
    exact hP l n m
  have hl : listOneP.run = listOne := funext hL
  have hleaf : (fun t => (leafCProgram piecesP listOneP).run (t, ctxOf railP.run ws r0)) =
      leafC TP.pieces listOne (ctxOf railP.run ws r0) := by
    funext t
    rw [leafCProgram_run, hpieces, hl]
  rw [hleaf]

end Join

end SymPlGH.Record.Direct.JoinProg
