module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms1
public import SymPlGH.Even.Direct.Cut.CutRunPrograms
public import SymPlGH.Even.Direct.EndBandsProgram

/-!
# The programs of the recipes of the owners

Lemma 14.23 (the interval calculation on the doubled ends). For the recipe of an owner, one pass over
its tokens gives the runs of its target ends (`tgtRunsProgram`, `tgtRuns_eq_foldC`), the first numbers of the blocks
of its ends are read off its context (`endBoundsJ`, `endBoundsProgram`, `endBoundsJ_eq`), and its local pieces of the joins
are the normalized pieces of the joins cut at these numbers (`ownerLocalProgram`, `ownerLocalProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

section Fold

variable {ws : WordProgram} {rail : Letter → Bool} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  (TP : TablePieces listOne tsrc) (r0 : Expr)

/-- **The runs of the target ends of a recipe from the fold with the context.** -/
theorem tgtRuns_eq_foldC (hrail : ∀ a, rail (dualLetter a) = rail a) :
    Expr.tgtRuns ws rail r0 r0 =
      ((r0.serialize.foldl (jstep (leafC TP.pieces listOne (ctxOf rail ws r0))) []).headD ([], [], [])).2.1 := by
  have h : leafC TP.pieces listOne (ctxOf rail ws r0) = leafTriple ws rail TP r0 := funext (leafC_eq TP r0 hrail)
  rw [h]
  have h2 := foldl_jstep_serialize ws rail TP r0 r0 [] []
  rw [List.append_nil] at h2
  rw [h2]
  rfl

end Fold

/-- **The first numbers of the blocks of the ends of a recipe from its context.** -/
def endBoundsJ (c : JCtx) : List ℕ := c.nret :: c.2.2.2.1.flatMap fun w => [c.rb w 0, c.nret + c.rb w 0]

/-- The end bounds of the owner context are the end bounds of the recipe. -/
theorem endBoundsJ_eq {ws : WordProgram} {rail : Letter → Bool} (hrail : ∀ a, rail (dualLetter a) = rail a)
    (r : Expr) : endBoundsJ (ctxOf rail ws r) = Expr.endBounds ws rail r := by
  unfold endBoundsJ Expr.endBounds
  rw [ctx_nret (r0 := r) hrail]
  congr 1
  refine List.flatMap_congr fun w _ => ?_
  rw [ctx_rb (r0 := r) hrail]

namespace CutGraph

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB WPB ifProgram ifProgram_run CPB cPsB refineAllProgram refineAllProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run exprTokensP exprTokensP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run consP consP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cAddrs cAddrs_run cRbProgram cRbProgram_run jctxProgram
  jctxProgram_run leafCProgram leafCProgram_run jfoldProgram jfoldProgram_run jTB jTgt jTgt_run jPcs jPcs_run runB
  PieceB foldl_jstepE_map joinPiecesProgram joinPiecesProgram_run normalizeProgram normalizeProgram_run)

section EndBounds

variable {I : Type} {eI : BitEncoding I}

/-- **The first numbers of the blocks of the ends of a recipe from its context as a program** (`endBoundsJ`). -/
def endBoundsProgram (c : Program I JCtx eI jCtxB) : Program I (List ℕ) eI (listBitEncoding NB) :=
  consP (cNret c) (flatMapWithProgram (cAddrs c)
    (consP (cRbProgram (inProgram c) (entProgram NB) (natProgram 0)) (singleProgram (addP (cNret (inProgram c)) (cRbProgram (inProgram c) (entProgram NB) (natProgram 0))))))

/-- Running the program `endBoundsProgram c` on `i` returns `endBoundsJ (c.run i)`. -/
@[simp] theorem endBoundsProgram_run (c : Program I JCtx eI jCtxB) (i : I) : (endBoundsProgram c).run i = endBoundsJ (c.run i) := by
  simp [endBoundsProgram, endBoundsJ, JCtx.nret]

end EndBounds

section Recipe

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- **The runs of the target ends of a recipe as a program**, input `(word program, recipe)`. -/
def tgtRunsProgram : Program (WordProgram × Expr) (List Run) (prodBitEncoding WPB exprBits) (listBitEncoding runB) :=
  let I := prodBitEncoding WPB exprBits
  let toks : Program _ (List Token) I (listBitEncoding tokenBits) := exprTokensP.comp (projectSecond _ _)
  let es : Program _ (List (Token × JCtx)) I (listBitEncoding (prodBitEncoding tokenBits jCtxB)) :=
    (attachRetainedToFramedList tokenBits jCtxB).comp (toks.fanout (jctxProgram railP))
  let st : Program _ (List JTriple) I (listBitEncoding jTB) :=
    (jfoldProgram (leafCProgram piecesP listOneP)).comp ((constant I (listBitEncoding jTB) []).fanout es)
  jTgt (getDP (natProgram 0) st ([], [], []))

/-- **The run of the program of the target runs**: the runs of the target ends of the recipe, the rails closed under
the dual and the pieces of the tables read by `piecesP`. -/
theorem tgtRunsProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (ws : WordProgram) (r0 : Expr) :
    (tgtRunsProgram railP piecesP listOneP).run (ws, r0) = Expr.tgtRuns ws railP.run r0 r0 := by
  simp only [tgtRunsProgram, jTgt_run, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    projectSecond_run, exprTokensP_run, attachRetainedToFramedList_run, jctxProgram_run, jfoldProgram_run]
  rw [foldl_jstepE_map, tgtRuns_eq_foldC TP r0 hrail, JoinProg.getD_zero_eq_headD]
  have hpieces : (fun l n m => piecesP.run (l, (n, m))) = TP.pieces := by
    funext l n m
    exact hP l n m
  have hl : listOneP.run = listOne := funext hL
  have hleaf : (fun t => (leafCProgram piecesP listOneP).run (t, ctxOf railP.run ws r0)) =
      leafC TP.pieces listOne (ctxOf railP.run ws r0) := by
    funext t
    rw [leafCProgram_run, hpieces, hl]
  rw [hleaf]

/-- **The local pieces of the joins of a recipe as a program**, input `(word program, recipe)`: the normalized pieces of
the joins, with no code, cut at the first numbers of the blocks of the ends. -/
def ownerLocalProgram : Program (WordProgram × Expr) (List (CPiece Unit)) (prodBitEncoding WPB exprBits)
    (cPsB unitBitEncoding) :=
  let I := prodBitEncoding WPB exprBits
  let pcs : Program _ (List Piece) I (listBitEncoding PieceB) :=
    normalizeProgram.comp (joinPiecesProgram railP piecesP listOneP)
  let coded : Program _ (List (CPiece Unit)) I (cPsB unitBitEncoding) :=
    mapWithProgram pcs ((entProgram PieceB).fanout (constant _ unitBitEncoding ()))
  (refineAllProgram unitBitEncoding).comp (coded.fanout (endBoundsProgram (jctxProgram railP)))

/-- **The run of the program of the local pieces**: the local pieces of the joins of the recipe of an owner. -/
theorem ownerLocalProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (p : MacroState) (r : Expr) :
    (ownerLocalProgram railP piecesP listOneP).run (p.1.1, r) = ownerJoinLocal railP.run listOne tsrc p TP r := by
  simp only [ownerLocalProgram, Program.comp_run, Program.fanout_run, refineAllProgram_run, mapWithProgram_run, entProgram_run,
    constant_run, endBoundsProgram_run, jctxProgram_run, normalizeProgram_run,
    joinPiecesProgram_run railP piecesP listOneP TP hrail hP hL, endBoundsJ_eq hrail]
  rfl

end Recipe

end CutGraph

end SymPlGH.Record.Direct
