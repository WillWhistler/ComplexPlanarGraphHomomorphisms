module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTokensPrinter
public import SymPlGH.Evaluation.Odd.Record.CompileBentRead

/-!
# The token word of the bent record with readers as a program

See Section 15.

The bent record with a reader on every letter (`Bend.bentReadRecord`) prints as the bent tree
state, a reader at every position of its gapped word (`Bend.readAllTokens`), and the caps. The stack
reading of the bent printer already carries the gapped word, so the readers are a list function of
it (`readAllTokensN`, `bentReadTokensN_eq`), printed by `bentReadTokensProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace BentFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open Bend

/-- The tokens of the reader at the position `q` of a word of letter codes. -/
def readStepN (w : List ℕ) (q : ℕ) : List ExprToken :=
  [(1, w.take q), (2, [w.getD q 0]), (4, []), (1, w.drop (q + 1)), (4, []), (3, [])]

/-- The tokens of the readers at every position of a word of letter codes. -/
def readAllTokensN (w : List ℕ) : List ExprToken := (List.range w.length).flatMap (readStepN w)

/-- The numeric reader tokens of the values of a word are its reader tokens. -/
theorem readAllTokensN_map {n : ℕ} (w : List (Fin n)) : readAllTokensN (w.map Fin.val) = readAllTokens w := by
  unfold readAllTokensN readAllTokens
  rw [List.length_map]
  apply List.flatMap_congr
  intro q hq
  have hq' : q < w.length := List.mem_range.mp hq
  simp [readStepN, readStepTokens, hq', List.map_take, List.map_drop, List.getD_eq_getElem?_getD]

variable (X : BTables)

/-- **The token word of the bent record with readers** from the token word of the record. -/
def bentReadTokensN (toks : List ExprToken) : List ExprToken :=
  ((toks.foldl (bstep X) []).headD emptyE).1.1 ++
    readAllTokensN (gapWordN X ((toks.foldl (bstep X) []).headD emptyE).1.2.1
      ((toks.foldl (bstep X) []).headD emptyE).1.2.2) ++
    pairTokensN X [] ((toks.foldl (bstep X) []).headD emptyE).1.2.1
      ((toks.foldl (bstep X) []).headD emptyE).1.2.2
      (((toks.drop (((toks.foldl (bstep X) []).headD emptyE).2.1.2.getD 0 0)).dropLast).map (embTokN X)) ++
    [(3, [])]

variable {X}
variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} {B : BendSignature S S' dual}

/-- The tokens of the bent tree are the first component of the bent data. -/
theorem tokens_bentTree {w : List (Fin n)} (y : TreeSyn S w) : (bentTree B y).tokens = (bentData B y).1 :=
  congrArg Prod.fst (bend_data B y)

/-- The tokens of the bent caps are the pair tokens of the bent data. -/
theorem tokens_bentCaps {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) :
    (bentCaps B y c).tokens =
      pairTokens B [] (bentData B y).2.1 (bentData B y).2.2 (c.tokens.map (embedTok B)) := by
  have h := bentRecord_tokens B y c
  rw [bentRecord_eq] at h
  simp only [Expr.tokens, bentTokens, tokens_bentTree] at h
  simpa using h

/-- **The bent printer with readers prints the token word of the bent record with readers.** -/
theorem bentReadTokensN_eq (hX : X.Reads B) {w : List (Fin n)} (y : TreeSyn S w) {c : Expr S w []}
    (hc : IsCapSystem c) :
    bentReadTokensN X (Expr.comp y.toExpr c).tokens = (bentReadRecord B y c).tokens := by
  have hf := foldl_bstep X (Expr.comp y.toExpr c) []
  rw [bentReadRecord_tokens, tokens_bentTree, tokens_bentCaps]
  unfold bentReadTokensN
  rw [hf]
  simp only [List.headD_cons, dataE, descB, compD_capSystem hc, dataE_toExpr hX y, codeD,
    List.getD_cons_zero, Expr.tokens]
  have hd : (y.toExpr.tokens ++ c.tokens ++ [(3, [])]).drop y.toExpr.tokens.length = c.tokens ++ [(3, [])] := by
    simp
  rw [hd, List.dropLast_concat, show ([] : List ℕ) = ([] : List (Fin n)).map Fin.val from rfl,
    pairTokensN_map hX, List.map_congr_left fun tok _ => embTokN_eq hX tok, gapWordN_map hX,
    readAllTokensN_map, (bend_data B y).symm]

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "GP" => prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding
local notation "GE" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
local notation "GF" => prodBitEncoding (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  natBitEncoding)) (listBitEncoding natBitEncoding)
local notation "EB" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding)
local notation "SB" => listBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding
  natBitEncoding (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding))

local notation "NNL" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- The gap word program computes the gap word. -/
theorem gapWordProgram_run' (Gf : Gaps × List ℕ) : (gapWordProgram X).run Gf = gapWordN X Gf.1 Gf.2 := by
  rcases Gf with ⟨G, fin⟩
  exact gapWordProgram_run X G fin

/-- `(q, w)` ↦ the tokens of the reader at `q`. -/
def readStepProgram : Program (ℕ × List ℕ) (List ExprToken) NNL TKL := by
  let q : Program (ℕ × List ℕ) ℕ NNL NB := projectFirst NB NL
  let w : Program (ℕ × List ℕ) (List ℕ) NNL NL := projectSecond NB NL
  let tok := fun (t : ℕ) (l : Program (ℕ × List ℕ) (List ℕ) NNL NL) => (constant NNL NB t).fanout l
  let letter := (singletonFramedList NB).comp ((selectFramedListGetD NB 0).comp (q.fanout w))
  let pre := (takeFramedList NB).comp (q.fanout w)
  let post := (dropVariableFramedList NB).comp ((add.comp (q.fanout (constant NNL NB 1))).fanout w)
  exact listFixedPrograms NNL TKB [tok 1 pre, tok 2 letter, tok 4 (constant NNL NL []), tok 1 post,
    tok 4 (constant NNL NL []), tok 3 (constant NNL NL [])]

/-- **The tokens of the readers at every position** as a program. -/
def readAllProgram : Program (List ℕ) (List ExprToken) NL TKL :=
  (flattenFramedList TKB).comp ((mapFramedList readStepProgram).comp
    ((attachRetainedToFramedList NB NL).comp
      (((framedPrefixRange NB).comp ((lengthFramedList NB).fanout (Program.identity NL))).fanout
        (Program.identity NL))))

/-- The read-all program computes the reader tokens. -/
theorem readAllProgram_run (w : List ℕ) : readAllProgram.run w = readAllTokensN w := by
  simp only [readAllProgram, Program.comp_run, Program.fanout_run, lengthFramedList_run, Program.identity_run,
    framedPrefixRange_run, min_self, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map, readAllTokensN, List.flatMap_def]
  congr 1

variable (X)

/-- **The token word of the bent record with readers** as a program: the bent printer with the
readers of the gapped word inserted before the caps. -/
def bentReadTokensProgram {M tb : ℕ} (hM : OutBound X M) (hT : TBound X tb) :
    Program (List ExprToken) (List ExprToken) TKL TKL := by
  let st := (bentFoldProgram hM hT).comp ((constant TKL SB []).fanout (Program.identity TKL))
  let top := (selectFramedListGetD EB emptyE).comp ((constant TKL NB 0).fanout st)
  let D := (projectFirst _ (prodBitEncoding (prodBitEncoding NB NL) NB)).comp top
  let toks := (projectFirst TL _).comp D
  let Gf := (projectSecond TL GF).comp D
  let G := (projectFirst GE NL).comp Gf
  let fin := (projectSecond GE NL).comp Gf
  let nl := (selectFramedListGetD NB 0).comp ((constant TKL NB 0).fanout ((projectSecond NB NL).comp
    ((projectFirst (prodBitEncoding NB NL) NB).comp ((projectSecond _ (prodBitEncoding (prodBitEncoding NB NL) NB)).comp top))))
  let caps := (mapFramedList (embTokProgram X)).comp ((dropLastFramedList TKB).comp
    ((dropVariableFramedList TKB).comp (nl.fanout (Program.identity TKL))))
  let heads := (pairHeadsProgram X).comp ((constant TKL NL []).fanout Gf)
  let fins := (closeHeadsProgram X).comp (((mapFramedList (projectSecond NL NB)).comp G).fanout
    (fin.fanout (constant TKL NL [])))
  let reads := readAllProgram.comp ((gapWordProgram X).comp Gf)
  let app := fun (p q : Program (List ExprToken) (List ExprToken) TKL TKL) => (appendFramedList TKB).comp (p.fanout q)
  exact app (app (app (app (app (app toks reads) heads) fins) caps) (pairThreesProgram.comp Gf))
    (constant TKL TKL [(3, [])])

/-- The program of the bent record with readers computes its tokens. -/
theorem bentReadTokensProgram_run {M tb : ℕ} (hM : OutBound X M) (hT : TBound X tb) (toks : List ExprToken) :
    (bentReadTokensProgram X hM hT).run toks = bentReadTokensN X toks := by
  simp (config := { zetaDelta := true }) only [bentReadTokensProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, Program.identity_run, bentFoldProgram_run,
    selectFramedListGetD_run, mapFramedList_run, dropLastFramedList_run, dropVariableFramedList_run,
    pairHeadsProgram_run', closeHeadsProgram_run, pairThreesProgram_run, appendFramedList_run,
    projectSecond_run_snd, readAllProgram_run, gapWordProgram_run']
  unfold bentReadTokensN
  rw [pairTokensN_eq]
  simp only [List.nil_append, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.append_assoc,
    List.getD_eq_getElem?_getD]
  rw [List.map_congr_left fun t _ => embTokProgram_run X t]

variable {X}

/-- **The printer of the bent record with readers** (Section 15). -/
theorem exists_bentReadTokensProgram (B : BendSignature S S' dual) :
    ∃ program : Program (List ExprToken) (List ExprToken) TKL TKL,
      ∀ {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []), IsCapSystem c →
        program.run (Expr.comp y.toExpr c).tokens = (bentReadRecord B y c).tokens := by
  obtain ⟨X, hX⟩ := exists_reads B
  obtain ⟨M, tb, hM, hT⟩ := exists_bounds X
  exact ⟨bentReadTokensProgram X hM hT, fun y c hc => by
    rw [bentReadTokensProgram_run, bentReadTokensN_eq hX y hc]⟩

/-- **The printer of the bent record with readers of a bend signature.** -/
def bentReadTokensProgramOf (B : BendSignature S S' dual) : Program (List ExprToken) (List ExprToken) TKL TKL :=
  Classical.choose (exists_bentReadTokensProgram B)

/-- On a tree and a cap system, the program of the bent record with readers prints the tokens of the bent record. -/
theorem bentReadTokensProgramOf_run (B : BendSignature S S' dual) {w : List (Fin n)} (y : TreeSyn S w)
    (c : Expr S w []) (hc : IsCapSystem c) :
    (bentReadTokensProgramOf B).run (Expr.comp y.toExpr c).tokens = (bentReadRecord B y c).tokens :=
  Classical.choose_spec (exists_bentReadTokensProgram B) y c hc

end BentFold

end SymPlGH.Evaluation.Odd.Record
