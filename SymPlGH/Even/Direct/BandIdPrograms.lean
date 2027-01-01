module

public import SymPlGH.Even.Direct.RetainedAtProgram
public import SymPlGH.Even.Direct.BandFirstsProgram

/-!
# The first read cap letters of the identifiers of the band systems as a program

See Section 14 (the interval calculation on the doubled ends). From the word
program, the recipe and a unary bound, one program builds the band system of the doubled ends and the cap blocks of
both kinds, finds the first occurrences of the identifiers over the blocks, and reads the letters off the rails back
from their numbers (`bandFirstsCProgram`). On a recipe typed for its circles, the rails closed under the dual, with at
most as many identifiers as the bound, these are the first read cap letters of the identifiers of the band systems
(`bandFirstsCProgram_run`, `bandIdPrograms`), for the route with the pieces of the letter sources read by the kinds of
the cores (`letterSrcPiecesProgram`, `routeIdPrograms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.JoinProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB WPB ifProgram ifProgram_run firstsB UB sysB SlB bandFirstsProgram
  bandFirstsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (optMapProgram optMapProgram_run subP subP_run addP addP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run consP consP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run zipP zipP_run)

section Firsts

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- **The first read cap letters of the identifiers of the band systems as a program**, input
`((word program, recipe), D)`. -/
def bandFirstsCProgram : Program ((WordProgram × Expr) × List Unit) (List (Option (ℕ × ℕ) × Option (ℕ × ℕ)))
    firstsInB firstsB :=
  let I := firstsInB
  let wr : Program _ (WordProgram × Expr) I (prodBitEncoding WPB exprBits) := projectFirst _ _
  let D : Program _ (List Unit) I UB := projectSecond _ _
  let S : Program _ (System Bool) I sysB := (endBandsProgram railP piecesP listOneP).comp wr
  let ctx : Program _ JCtx I jCtxB := (jctxProgram railP).comp wr
  let r : Program _ Expr I exprBits := (projectSecond _ _).comp wr
  let fo (u : Bool) : Program _ (List (Option ℕ)) I (listBitEncoding (optionBitEncoding NB)) :=
    bandFirstsProgram.comp ((S.fanout ((capBlocksCProgram u).comp (ctx.fanout r))).fanout D)
  let E := prodBitEncoding (prodBitEncoding (optionBitEncoding NB) (optionBitEncoding NB)) I
  let ra (o : Program ((Option ℕ × Option ℕ) × ((WordProgram × Expr) × List Unit)) (Option ℕ) E
      (optionBitEncoding NB)) :
      Program ((Option ℕ × Option ℕ) × ((WordProgram × Expr) × List Unit)) (Option (ℕ × ℕ)) E
        (optionBitEncoding (prodBitEncoding NB NB)) :=
    optMapProgram o (inProgram ctx) retainedAtCProgram 0 (0, 0)
  mapWithProgram (zipP none (fo false) (fo true))
    ((ra ((projectFirst _ _).comp (entProgram _))).fanout (ra ((projectSecond _ _).comp (entProgram _))))

/-- **The run of the program of the first read cap letters**: on a recipe typed for its circles, the rails closed under
the dual, with at most as many identifiers as the bound, the first read cap letters of the identifiers of the band
systems. -/
theorem bandFirstsCProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = listOne l)
    (ws : WordProgram) (r : Expr) (D : List Unit) (hr : r.CircleTyped ws listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hD : (bandOrbitIds railP.run TP).count ws r ≤ D.length) :
    (bandFirstsCProgram railP piecesP listOneP).run ((ws, r), D) =
      capFirsts ((bandOrbitIds railP.run TP).idOf ws r) ws railP.run r D.length := by
  have hwf := (Expr.endBands_spec (TP := TP) hr hrail).1
  rw [Expr.capFirsts_band]
  simp only [bandFirstsCProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, endBandsProgram_run railP piecesP listOneP TP hrail hP hL, jctxProgram_run,
    capBlocksCProgram_run hrail, bandFirstsProgram_run hwf _ D hD, optMapProgram_run, entProgram_run, inProgram_run,
    retainedAtCProgram_run, retainedAtC_eq hrail]
  rw [List.map_zip_eq_zipWith]
  rfl

/-- **The orbit identifier programs of the band systems**, the pieces of the tables read by `piecesP`. -/
def bandIdPrograms {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = listOne l) :
    OrbitIdPrograms (bandOrbitIds railP.run TP) where
  firsts := bandFirstsCProgram railP piecesP listOneP
  firsts_run ws r D hr hrail hD := bandFirstsCProgram_run railP piecesP listOneP TP hP hL ws r D hr hrail hD

end Firsts

/-! ## The route -/

/-- The kind of a core as a number: `1` for a slide, `2` for a cup, `3` for a doubling, `4` for a deletion, else `0`. -/
def coreTag : Option CoreKind → ℕ
  | some (.sl _) => 1
  | some (.cu _) => 2
  | some (.dp _) => 3
  | some (.dl _) => 4
  | _ => 0

section Route

variable (transportLabel : ℕ) (tagP : Program ℕ ℕ NB NB)

/-- **The pieces of the letter sources of a table of the route as a program**, input `(l, (n, m))`, the kinds of the
cores read by `tagP` (`letterSrcPieces`). -/
def letterSrcPiecesProgram : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding PieceB) :=
  let I := prodBitEncoding NB (prodBitEncoding NB NB)
  let l : Program _ ℕ I NB := projectFirst _ _
  let n : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let m : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let tg : Program _ ℕ I NB := tagP.comp l
  let h : Program _ ℕ I NB := divTwo.comp (subP m n)
  let f : Program _ Bool I BB := constant I BB false
  let t : Program _ Bool I BB := constant I BB true
  let sl : Program _ (List Piece) I (listBitEncoding PieceB) :=
    consP (mkPieceProgram (natProgram 0) (subP (addP n m) h) h t)
      (consP (mkPieceProgram h (natProgram 0) n f) (singleProgram (mkPieceProgram (addP h n) n (subP (subP m h) n) t)))
  let cu : Program _ (List Piece) I (listBitEncoding PieceB) :=
    consP (mkPieceProgram (natProgram 0) (natProgram 0) (natProgram 1) f) (singleProgram (mkPieceProgram (natProgram 2) (natProgram 1) (natProgram 1) f))
  let dp : Program _ (List Piece) I (listBitEncoding PieceB) :=
    consP (mkPieceProgram (natProgram 0) (natProgram 0) (natProgram 1) f) (consP (mkPieceProgram (natProgram 2) (addP n (natProgram 3)) (natProgram 1) f)
      (consP (mkPieceProgram (natProgram 3) (addP n (natProgram 2)) (natProgram 1) f) (singleProgram (mkPieceProgram (natProgram 5) (natProgram 2) (natProgram 1) f))))
  let dl : Program _ (List Piece) I (listBitEncoding PieceB) := singleProgram (mkPieceProgram (natProgram 0) (natProgram 1) m f)
  ifProgram (isNatProgram l transportLabel) (singleProgram (mkPieceProgram (natProgram 1) (natProgram 0) (subP m (natProgram 1)) f))
    (ifProgram (isNatProgram tg 1) sl (ifProgram (isNatProgram tg 2) cu (ifProgram (isNatProgram tg 3) dp (ifProgram (isNatProgram tg 4) dl (constant I _ [])))))

/-- Under `htag`, running the program `letterSrcPiecesProgram transportLabel tagP` on `(l, (n, m))`
returns `letterSrcPieces transportLabel coreOf l n m`. -/
theorem letterSrcPiecesProgram_run {coreOf : ℕ → Option CoreKind} (htag : ∀ l, tagP.run l = coreTag (coreOf l))
    (l n m : ℕ) :
    (letterSrcPiecesProgram transportLabel tagP).run (l, (n, m)) = letterSrcPieces transportLabel coreOf l n m := by
  unfold letterSrcPieces
  by_cases hl : l = transportLabel
  · simp [letterSrcPiecesProgram, hl]
  · rcases hc : coreOf l with _ | k
    · simp [letterSrcPiecesProgram, hl, htag, hc, coreTag]
    · cases k <;> simp [letterSrcPiecesProgram, hl, htag, hc, coreTag, divTwo_run]

/-- **The orbit identifier programs of the route**, the rails read by `railP`, list `1` by `listOneP` and the kinds of
the cores by `tagP`. -/
def routeIdPrograms (coreOf : ℕ → Option CoreKind) {listOne : ℕ → Bool}
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
    (hL : ∀ l, listOneP.run l = listOne l) (htag : ∀ l, tagP.run l = coreTag (coreOf l)) :
    OrbitIdPrograms (routeOrbitIds transportLabel coreOf listOne railP.run) :=
  bandIdPrograms railP (letterSrcPiecesProgram transportLabel tagP) listOneP (letterSrcTablePieces listOne)
    (fun l n m => letterSrcPiecesProgram_run transportLabel tagP htag l n m) hL

end Route

end SymPlGH.Record.Direct.JoinProg
