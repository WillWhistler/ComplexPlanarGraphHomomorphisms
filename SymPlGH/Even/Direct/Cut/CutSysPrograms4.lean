module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms3

/-!
# The data of the vertices of the cut graph as a program

Lemma 14.23 (the interval calculation from numbers). One pass over the vertices computes at every vertex
its kind, its number of letters off the rails and the first coordinate of its block, the runs of the exposed ends of
its ports, and at an owner the coded pieces of its joins, its letter swaps and the first numbers of the blocks of its
ends (`VRec`, `vrecC`, `vrecProgram`, `vrecProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB MSB tableB ifProgram ifProgram_run optCase optCase_run kindProgram CPB
  cPsB mkCP mkCP_run cpD cpI cpL cpR cpD_run cpI_run cpL_run cpR_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run takeP takeP_run
  lookupDP lookupDP_run exprTokensP exprTokensP_run sumNP sumNP_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run ltP ltP_run singleProgram singleProgram_run consP
  consP_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run jctxProgram jctxProgram_run runB PieceB)

/-! ## The data of a vertex -/

/-- **The data of a vertex**: its kind, its number of letters off the rails and the first coordinate of its block,
the runs of its ports, and the coded pieces of its joins, its letter swaps and the first numbers of the blocks of its
ends. -/
abbrev VRec := (Bool × ℕ × ℕ) × (List (List Run) × (List (CPiece CutCode) × (List (CPiece CutCode) × List ℕ)))

/-- The encoding of the data of a vertex. -/
abbrev vRecB : BitEncoding VRec :=
  prodBitEncoding (prodBitEncoding BB (prodBitEncoding NB NB)) (prodBitEncoding (listBitEncoding runsB)
    (prodBitEncoding (cPsB cutCodeBits) (prodBitEncoding (cPsB cutCodeBits) (listBitEncoding NB))))

section Defs

variable (rail : Letter → Bool) (p : MacroState)

/-- The letter swap pieces of an owner from numbers. -/
def swapAtC (v : ℕ) (r : Expr) : List (CPiece CutCode) :=
  if 0 < (ctxOf rail p.1.1 r).nret then
    [((totalC rail p + voffC rail p v, voffC rail p v + (ctxOf rail p.1.1 r).nret, (ctxOf rail p.1.1 r).nret, false),
        idCode),
      ((totalC rail p + voffC rail p v + (ctxOf rail p.1.1 r).nret, voffC rail p v, (ctxOf rail p.1.1 r).nret, false),
        idCode)]
  else []

/-- The first numbers of the blocks of the ends of an owner at both kinds of states, from numbers. -/
def bbsC (v : ℕ) (r : Expr) : List ℕ :=
  (Expr.endBounds p.1.1 rail r).flatMap fun z => [voffC rail p v + z, totalC rail p + voffC rail p v + z]

/-- **The data of a vertex from numbers.** -/
def vrecC {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc) (lt : LTT)
    (voff : List (ℕ × ℕ)) (v : ℕ) : VRec :=
  match (vertexAt p v).1 with
  | .inr r =>
      ((true, (ctxOf rail p.1.1 r).nret, voffC rail p v),
        ((List.range (vertexAt p v).2.length).map (portRunsC rail p v),
          (ownerJoinC lt ((voff.lookup v).getD 0) (voffC rail p v) (totalC rail p) (ctxOf rail p.1.1 r) r
              (ownerJoinLocal rail listOne tsrc p TP r),
            (swapAtC rail p v r, bbsC rail p v r))))
  | .inl _ =>
      ((false, 0, voffC rail p v), ((List.range (vertexAt p v).2.length).map (portRunsC rail p v), ([], ([], []))))

end Defs

/-- Mapping after pairing with indices is a map over the range of the length. -/
theorem map_mapIdx_pair {α β : Type} (l : List α) (d : α) (F : ℕ × α → β) :
    (l.mapIdx fun k a => (k, a)).map F = (List.range l.length).map fun k => F (k, l.getD k d) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp only [List.length_map, List.length_mapIdx] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-! ## The data of a vertex as a program -/

section Program

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- The input of the data of a vertex: the vertex with its number, and the data with the sizes. -/
abbrev VIn := (ℕ × MacroVertex) × SB
/-- The encoding of the input of the data of a vertex. -/
abbrev vInB : BitEncoding VIn := prodBitEncoding (prodBitEncoding NB macroVertexBits) sBB

section Access

variable {I : Type} {eI : BitEncoding I} (y : Program I VIn eI vInB)

/-- The number of the vertex. -/
def yV : Program I ℕ eI NB := fstK (fstK y)
/-- The ports of the vertex. -/
def yPorts : Program I (List (ℕ × Bool)) eI RB := sndK (sndK (fstK y))
/-- The sizes of the blocks. -/
def ySizes : Program I (List ℕ) eI (listBitEncoding NB) := fstK (fstK (sndK y))
/-- The lengths of the words. -/
def yLens : Program I (List ℕ) eI (listBitEncoding NB) := sndK (sndK (fstK (sndK y)))
/-- The data. -/
def yX : Program I CSIn eI cSInB := sndK (sndK y)
/-- The first coordinate of the block of the vertex. -/
def yOff : Program I ℕ eI NB := sumTakeProgram (yV y) (ySizes y)
/-- The number of ends. -/
def yN : Program I ℕ eI NB := sumNP (ySizes y)

/-- Running the program `yV y` on `i` returns `(y.run i).1.1`. -/
@[simp] theorem yV_run (i : I) : (yV y).run i = (y.run i).1.1 := rfl
/-- Running the program `yPorts y` on `i` returns `(y.run i).1.2.2`. -/
@[simp] theorem yPorts_run (i : I) : (yPorts y).run i = (y.run i).1.2.2 := rfl
/-- Running the program `ySizes y` on `i` returns `(y.run i).2.1.1`. -/
@[simp] theorem ySizes_run (i : I) : (ySizes y).run i = (y.run i).2.1.1 := rfl
/-- Running the program `yLens y` on `i` returns `(y.run i).2.1.2.2`. -/
@[simp] theorem yLens_run (i : I) : (yLens y).run i = (y.run i).2.1.2.2 := rfl
/-- Running the program `yX y` on `i` returns `(y.run i).2.2`. -/
@[simp] theorem yX_run (i : I) : (yX y).run i = (y.run i).2.2 := rfl
/-- Running the program `yOff y` on `i` returns `((y.run i).2.1.1.take (y.run i).1.1).sum`. -/
@[simp] theorem yOff_run (i : I) : (yOff y).run i = ((y.run i).2.1.1.take (y.run i).1.1).sum := by
  simp [yOff]
/-- Running the program `yN y` on `i` returns `(y.run i).2.1.1.sum`. -/
@[simp] theorem yN_run (i : I) : (yN y).run i = (y.run i).2.1.1.sum := by simp [yN]

end Access

/-- The offset of a port in its vertex and the length of its word, input `((k, port), input)`. -/
def portOffLenProgram {I : Type} {eI : BitEncoding I} (y : Program I VIn eI vInB) :
    Program ((ℕ × (ℕ × Bool)) × I) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB PB) eI) (prodBitEncoding NB NB) :=
  let kq : Program ((ℕ × (ℕ × Bool)) × I) (ℕ × (ℕ × Bool)) _ (prodBitEncoding NB PB) := entProgram _
  let len (e : Program ((ℕ × (ℕ × Bool)) × I) ℕ (prodBitEncoding (prodBitEncoding NB PB) eI) NB) :=
    ribLenProgram (inProgram (yLens y)) (inProgram (xTab (yX y))) e
  (sumNP (mapWithProgram (takeP (fstK kq) (inProgram (yPorts y)))
    (ribLenProgram (inProgram (inProgram (yLens y))) (inProgram (inProgram (xTab (yX y)))) (fstK (entProgram PB))))).fanout (len (fstK (sndK kq)))

/-- Running the port offset program returns the offset and length of the port. -/
theorem portOffLenProgram_run {I : Type} {eI : BitEncoding I} (y : Program I VIn eI vInB) (k : ℕ) (q : ℕ × Bool)
    (i : I) : (portOffLenProgram y).run ((k, q), i) =
      ((((y.run i).1.2.2.take k).map fun q' => ((y.run i).2.1.2.2.getD ((((y.run i).2.2.1.1.2.1).lookup q'.1).getD 0)
        0)).sum, (y.run i).2.1.2.2.getD ((((y.run i).2.2.1.1.2.1).lookup q.1).getD 0) 0) := by
  simp [portOffLenProgram]

/-- **The runs of a port of a coupon node**, input `((k, port), input)`. -/
def couponRunsProgram : Program ((ℕ × (ℕ × Bool)) × VIn) (List Run) (prodBitEncoding (prodBitEncoding NB PB) vInB) runsB :=
  let y : Program VIn VIn vInB vInB := Program.identity _
  let ol := portOffLenProgram y
  singleProgram (mkRunProgram (addP (inProgram (yOff y)) (fstK ol)) (sndK ol) (constant _ BB false))

/-- **The data of a coupon node as a program.** -/
def couponRecProgram : Program VIn VRec vInB vRecB :=
  let y : Program VIn VIn vInB vInB := Program.identity _
  ((constant _ BB false).fanout ((natProgram 0).fanout (yOff y))).fanout
    ((mapWithProgram (enumProgram (yPorts y)) couponRunsProgram).fanout ((constant _ _ []).fanout ((constant _ _ []).fanout
      (constant _ _ []))))

/-- The input of the data of an owner: the recipe and the input of the vertex. -/
abbrev OIn := Expr × VIn
/-- The encoding of the input of the data of an owner. -/
abbrev oInB : BitEncoding OIn := prodBitEncoding exprBits vInB

/-- The context of an owner: its context, the runs of its target ends, its tokens and its variable offset, with the
input. -/
abbrev OCx := (JCtx × (List Run × (List Token × ℕ))) × OIn
/-- The encoding of the context of an owner. -/
abbrev oCxB : BitEncoding OCx :=
  prodBitEncoding (prodBitEncoding jCtxB (prodBitEncoding runsB (prodBitEncoding (listBitEncoding tokenBits) NB))) oInB

/-- **The context of an owner as a program.** -/
def ownerCxProgram : Program OIn OCx oInB oCxB :=
  let r : Program OIn Expr oInB exprBits := projectFirst _ _
  let y : Program OIn VIn oInB vInB := projectSecond _ _
  let ws := xWs (yX y)
  ((((jctxProgram railP).comp (ws.fanout r)).fanout (((tgtRunsProgram railP piecesP listOneP).comp (ws.fanout r)).fanout
    ((exprTokensP.comp r).fanout (lookupDP (yV y) (xVoff (yX y)) (natProgram 0)))))).fanout (Program.identity _)

section CxAccess

variable {I : Type} {eI : BitEncoding I} (c : Program I OCx eI oCxB)

/-- The context of the recipe. -/
def cJ : Program I JCtx eI jCtxB := fstK (fstK c)
/-- The runs of the target ends. -/
def cTr : Program I (List Run) eI runsB := fstK (sndK (fstK c))
/-- The tokens of the recipe. -/
def cToks : Program I (List Token) eI (listBitEncoding tokenBits) := fstK (sndK (sndK (fstK c)))
/-- The variable offset of the owner. -/
def cVo : Program I ℕ eI NB := sndK (sndK (sndK (fstK c)))
/-- The recipe. -/
def cR : Program I Expr eI exprBits := fstK (sndK c)
/-- The input of the vertex. -/
def cY : Program I VIn eI vInB := sndK (sndK c)

end CxAccess

/-- **The runs of a port of an owner**, input `((k, port), context)`. -/
def ownerRunsProgram : Program ((ℕ × (ℕ × Bool)) × OCx) (List Run) (prodBitEncoding (prodBitEncoding NB PB) oCxB) runsB :=
  let c : Program OCx OCx oCxB oCxB := Program.identity _
  let ol := portOffLenProgram (cY c)
  shiftRunsProgram (inProgram (yOff (cY c))) (sliceRunsProgram.comp ((ol).fanout (inProgram (cTr c))))

/-- **The coded piece of the joins of an owner at its block**, input `(local piece, context)`. -/
def ownerPieceProgram : Program (CPiece Unit × OCx) (CPiece CutCode) (prodBitEncoding (CPB unitBitEncoding) oCxB)
    (CPB cutCodeBits) :=
  let q : Program _ (CPiece Unit) _ (CPB unitBitEncoding) := entProgram _
  let c : Program OCx OCx oCxB oCxB := Program.identity _
  let off := inProgram (yOff (cY c))
  mkCP (addP off (cpD q)) (addP (addP (inProgram (yN (cY c))) off) (cpI q)) (cpL q) (cpR q)
    (ownerCodeProgram.comp (((projectFirst PieceB unitBitEncoding).comp q).fanout ((inProgram (cJ c)).fanout
      (((inProgram (cToks c)).fanout (inProgram (xLt (yX (cY c))))).fanout (inProgram (cVo c))))))

/-- **The data of an owner as a program**, input `(recipe, input)`. -/
def ownerRecProgram : Program OIn VRec oInB vRecB :=
  let c : Program OCx OCx oCxB oCxB := Program.identity _
  let nret := cNret (cJ c)
  let off := yOff (cY c)
  let N := yN (cY c)
  let swaps : Program OCx (List (CPiece CutCode)) oCxB (cPsB cutCodeBits) :=
    ifProgram (ltP (natProgram 0) nret)
      (consP (mkCP (addP N off) (addP off nret) nret (constant _ BB false) (constant _ cutCodeBits idCode))
        (singleProgram (mkCP (addP (addP N off) nret) off nret (constant _ BB false) (constant _ cutCodeBits idCode))))
      (constant _ _ [])
  let bbs : Program OCx (List ℕ) oCxB (listBitEncoding NB) :=
    flatMapWithProgram (endBoundsProgram (cJ c)) (consP (addP (inProgram off) (entProgram NB))
      (singleProgram (addP (addP (inProgram N) (inProgram off)) (entProgram NB))))
  let joins : Program OCx (List (CPiece CutCode)) oCxB (cPsB cutCodeBits) :=
    mapWithProgram ((ownerLocalProgram railP piecesP listOneP).comp ((xWs (yX (cY c))).fanout (cR c))) ownerPieceProgram
  (((constant _ BB true).fanout (nret.fanout off)).fanout
    ((mapWithProgram (enumProgram (yPorts (cY c))) ownerRunsProgram).fanout (joins.fanout (swaps.fanout bbs)))).comp
    (ownerCxProgram railP piecesP listOneP)

/-- **The data of a vertex as a program**, input `((v, vertex), data with the sizes)`. -/
def vrecProgram : Program VIn VRec vInB vRecB :=
  let y : Program VIn VIn vInB vInB := Program.identity _
  let kinds : Program VIn (Option ℕ × Option Expr) vInB _ := kindProgram.comp (fstK (sndK (fstK y)))
  optCase (sndK kinds) (.identity 0) ((ownerRecProgram railP piecesP listOneP).comp
    ((projectFirst exprBits vInB).fanout (projectSecond exprBits vInB))) couponRecProgram

/-- **The run of the program of the data of a vertex**: the data of the vertex from numbers, the rails closed under
the dual and the pieces of the tables read by `piecesP`. -/
theorem vrecProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (x : CSIn) (v : ℕ) :
    (vrecProgram railP piecesP listOneP).run ((v, vertexAt x.1 v),
        ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)) =
      vrecC railP.run x.1 TP x.2.1 x.2.2.1 v := by
  have hoff : ((sizesC railP.run x.1).take v).sum = voffC railP.run x.1 v := rfl
  have hN : (sizesC railP.run x.1).sum = totalC railP.run x.1 := rfl
  have hlen : ∀ q : ℕ × Bool, (lensS x.1).getD (((x.1.1.2.1).lookup q.1).getD 0) 0 = portLen x.1 q :=
    fun q => (portLen_eq q).symm
  have hpo : ∀ k, (((vertexAt x.1 v).2.take k).map fun q' =>
      (lensS x.1).getD (((x.1.1.2.1).lookup q'.1).getD 0) 0).sum = portOffset x.1 v k := fun k => by
    unfold portOffset
    congr 1
    exact List.map_congr_left fun q _ => hlen q
  unfold vrecProgram vrecC
  rw [optCase_run]
  cases hk : (vertexAt x.1 v).1 with
  | inl c =>
      simp only [Program.comp_run, fstK_run, sndK_run, Program.identity_run, kindProgram,
        twoWaySumProgram_run_inl, hk, Program.fanout_run, optionSome_run, constant_run]
      simp only [couponRecProgram, Program.fanout_run, constant_run, natProgram_run, yOff_run, Program.identity_run,
        mapWithProgram_run, enumProgram_run, yPorts_run, hoff]
      congr 2
      rw [map_mapIdx_pair _ (0, false)]
      refine List.map_congr_left fun k _ => ?_
      simp only [couponRunsProgram, singleProgram_run, mkRunProgram_run, addP_run, inProgram_run, yOff_run, Program.identity_run,
        fstK_run, sndK_run, portOffLenProgram_run, constant_run, portRunsC, hk, hoff]
      rw [hpo, hlen]
      rfl
  | inr r =>
      simp only [Program.comp_run, fstK_run, sndK_run, Program.identity_run, kindProgram,
        twoWaySumProgram_run_inr, hk, Program.fanout_run, optionSome_run, constant_run]
      simp only [ownerRecProgram, ownerCxProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
        projectFirst_run, projectSecond_run, cJ, cR, cY, fstK_run, sndK_run, cNret_run,
        jctxProgram_run, yOff_run, yN_run, yV_run, xWs_run, xVoff_run, yX_run, lookupDP_run, natProgram_run,
        exprTokensP_run, tgtRunsProgram_run railP piecesP listOneP TP hrail hP hL, mapWithProgram_run, enumProgram_run,
        yPorts_run, flatMapWithProgram_run, endBoundsProgram_run, ifProgram_run, ltP_run, consP_run, singleProgram_run, mkCP_run, addP_run,
        inProgram_run, entProgram_run, hoff, hN, endBoundsJ_eq hrail, ownerLocalProgram_run railP piecesP listOneP TP hrail hP hL]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · rfl
      · rw [map_mapIdx_pair _ (0, false)]
        refine List.map_congr_left fun k _ => ?_
        simp only [ownerRunsProgram, shiftRunsProgram_run, inProgram_run, yOff_run, cY, sndK_run, Program.identity_run,
          Program.comp_run, Program.fanout_run, portOffLenProgram_run, cTr, fstK_run, sliceRunsProgram_run, portRunsC, hk, hoff]
        rw [hpo, hlen]
        rfl
      · unfold ownerJoinC
        refine List.map_congr_left fun q _ => ?_
        simp only [ownerPieceProgram, mkCP_run, addP_run, inProgram_run, yOff_run, yN_run, cY, cJ, cToks, cVo, sndK_run,
          fstK_run, Program.identity_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
          entProgram_run, xLt_run, yX_run, hoff, hN]
        rw [ownerCodeProgram_run]
      · unfold swapAtC
        by_cases h : 0 < (ctxOf railP.run x.1.1.1 r).2.2.2.2 <;> simp [h, JCtx.nret]
      · unfold bbsC
        rfl

end Program

end SymPlGH.Record.Direct.CutGraph
