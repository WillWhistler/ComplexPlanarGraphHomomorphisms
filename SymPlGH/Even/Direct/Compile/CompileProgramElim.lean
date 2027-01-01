module

public import SymPlGH.Even.Direct.Compile.CompileProgramSize
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.EncodedWordLift
public import SymPlGH.Complexity.Structured.EncodeAsBits

/-!
# The program of the elimination

Lemmas 14.23 and 14.34. The closed expression of a list of nodes is computed by
one structured program (`eliminationProgram`): from the address `e0` of an empty word, the ribbon
table and the tokens of the nodes, it runs one step of the elimination per ribbon
(`eliminateFold`, polynomial by `elimStep_prefixBound`) and prints the closing tensor product. Its
run is the token list of `closeNodes e0 (eliminate e0 addr k nodes)` for the address map of the table
and `k` its number of ribbons (`eliminationProgram_run`). A program printing the tokens of an
expression is a program for the expression in `compressBits` (`exprOfTokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

/-- The bit encoding of a ribbon table. -/
abbrev tableB : BitEncoding (List (ℕ × ℕ)) := listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

/-- The address map of a ribbon table (`0` off the table), as `ribbonAddr` reads it. -/
def tableAddr (table : List (ℕ × ℕ)) (e : ℕ) : ℕ := (table.lookup e).getD 0

/-- The context of the moves from `e0` and a ribbon table. -/
def ctxProgram : Program (ℕ × List (ℕ × ℕ)) Ctx (prodBitEncoding NB tableB) CtxB :=
  (projectFirst NB tableB).fanout
    (((mapFramedList (projectFirst NB NB)).comp (projectSecond NB tableB)).fanout
      ((mapFramedList (projectSecond NB NB)).comp (projectSecond NB tableB)))

/-- Running the program `ctxProgram` on `(e0,table)` returns `(e0,(table.map Prod.fst,table.map
Prod.snd))`. -/
theorem ctxProgram_run (e0 : ℕ) (table : List (ℕ × ℕ)) :
    ctxProgram.run (e0,table) = (e0,(table.map Prod.fst,table.map Prod.snd)) := by
  simp only [ctxProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, mapFramedList_run]
  rfl

/-- The context address of a table is its table address. -/
theorem ctxAddr_ctx (e0 : ℕ) (table : List (ℕ × ℕ)) :
    ctxAddr (e0,(table.map Prod.fst,table.map Prod.snd)) = tableAddr table := by
  funext e
  exact (lookup_eq_tblAddr table e).symm

end SymPlGH.Record.Direct.CompileProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record

/-- **A program printing the tokens of expressions is a program for the expressions** in
`compressBits` (the same machine; `compressBits` is the framed list of tokens). -/
def exprOfTokens {n : ℕ} {S : CouponSignature n} {I : Type} {eI : BitEncoding I}
    (P : Program I (List CToken) eI (listBitEncoding ctokenBits)) (f : I → CExpr S)
    (hf : ∀ i, P.run i = (f i).tokens) : Program I (CExpr S) eI compressBits :=
  Structured.Program.ofEncodedWord compressBits ((encodeAsBits (listBitEncoding ctokenBits)).comp P) f
    fun i => by simp [encodeAsBits_run, hf i, compressBits_encode]

/-- Under `hf`, running the program `exprOfTokens P f hf` on `i` returns `f i`. -/
@[simp] theorem exprOfTokens_run {n : ℕ} {S : CouponSignature n} {I : Type} {eI : BitEncoding I}
    (P : Program I (List CToken) eI (listBitEncoding ctokenBits)) (f : I → CExpr S)
    (hf : ∀ i, P.run i = (f i).tokens) (i : I) : (exprOfTokens P f hf).run i = f i := rfl

end SymPlGH.Record.Direct
