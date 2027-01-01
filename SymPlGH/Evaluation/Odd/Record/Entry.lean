module

public import SymPlGH.Evaluation.Odd.Record.Assembly
public import SymPlGH.Evaluation.Odd.Record.Tokens
public import SymPlGH.Evaluation.Odd.Record.Factor
public import SymPlGH.Evaluation.Odd.Record.KindTokens

/-!
# The shape of the record expression and the entry program

Theorem 15.20 (the inside of the perimeter is a tree of bounded
vertices; outside it the arcs form a noncrossing matching closed by the ordered caps),
Lemma 15.24 (complete entries from the tree state `u` and the cup state
`v`, `F(z) = ζ_α(v^* u)`, by Theorem 15.22 and Lemma 15.24).

* `IsTreeState`: expressions from the empty word built from states (coupons without input),
  coupons with one input attached at one letter (the edges of the spanning tree), readers on
  single letters, and juxtaposition (Section 15).
* `IsCapSystem`: expressions to the empty word closing adjacent letters by caps of the datum,
  one at a time (Section 15).
* `RecordShape e`: `e` is a tree state followed by a cap system.
* `Bend.IsFlatTreeState`: tree states without grows: states, states inserted at gaps of the word,
  readers on single letters and juxtaposition; no strand joins two coupons (Section 15).
* `Bend.FlatRecordShape e`: `e` is a tree state without grows followed by a cap system, the shape
  of Theorem 15.20.
* `RecordCompilationProgram`: the record compilation with a program printing the token word of
  the expression of every input, and the flat shape of every expression.
* `RecordEntryProgram`: a program which, from the token word of a closed expression of the flat
  shape and a tuple, returns the entry of the record on tuples (Section 15).
* `entryProgram`, `entryProgram_run`: the entry field of `OddRecordEvaluation`.
* `RecordLegKinds`: blocks of labels for the kinds of the labels of the record terms (a slot
  permutation, a reader slot of a letter), injective on codes and defined at every code where a
  record is nonzero.
* `oddRecordEvaluation_of_programs`: `OddRecordEvaluation` from the compilation program, the
  entry program, the blocks of labels, the family of the block records, the witness program, with
  the factor of `Factor.lean`; the kinds of an input are read from its token word
  (`kindTokensProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation

variable {n : ℕ} {S : CouponSignature n}

/-! ## The shape of Theorem 15.20 -/

/-- **Tree states** (Section 15): states (coupons without input), a coupon with one input
attached at one letter (a physical edge of the spanning tree, composed inside the tree state),
a reader on one letter, and juxtaposition. -/
inductive IsTreeState : ∀ {w : List (Fin n)}, Expr S [] w → Prop
  | state (k : Fin S.coupons) (h : S.input k = []) :
      IsTreeState (w := S.output k) (h ▸ Expr.coupon k)
  | grow {l r : List (Fin n)} {a : Fin n} (s : Expr S [] (l ++ [a] ++ r)) (k : Fin S.coupons)
      (h : S.input k = [a]) :
      IsTreeState s →
        IsTreeState (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
          (h ▸ Expr.coupon k : Expr S [a] (S.output k))) (Expr.id r)))
  | read {l r : List (Fin n)} {a : Fin n} (s : Expr S [] (l ++ [a] ++ r)) :
      IsTreeState s →
        IsTreeState (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))
  | juxtapose {w w' : List (Fin n)} (s : Expr S [] w) (s' : Expr S [] w') :
      IsTreeState s → IsTreeState s' → IsTreeState (Expr.tensor s s')

/-- **Cap systems** (for Lemma 15.23): close two adjacent letters by a cap coupon (a coupon with
empty output), then continue; the empty word is closed by its identity. -/
inductive IsCapSystem : ∀ {w : List (Fin n)}, Expr S w [] → Prop
  | done : IsCapSystem (Expr.id [])
  | cap {l r : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = [])
      (rest : Expr S (l ++ [] ++ r) []) :
      IsCapSystem rest →
        IsCapSystem (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr S (S.input k) [])) (Expr.id r)) rest)

namespace Bend

/-- **Tree states without grows** (Theorem 15.20): states, a state inserted in a gap of the
word (its reference loop passes the letters before the gap), readers on single letters, and
juxtaposition. -/
inductive IsFlatTreeState {S : CouponSignature n} : ∀ {w : List (Fin n)}, Expr S [] w → Prop
  | state (k : Fin S.coupons) (h : S.input k = []) :
      IsFlatTreeState (w := S.output k) (h ▸ Expr.coupon k)
  | insert {l r : List (Fin n)} (s : Expr S [] (l ++ [] ++ r)) (k : Fin S.coupons)
      (h : S.input k = []) :
      IsFlatTreeState s →
        IsFlatTreeState (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
          (h ▸ Expr.coupon k : Expr S [] (S.output k))) (Expr.id r)))
  | read {l r : List (Fin n)} {a : Fin n} (s : Expr S [] (l ++ [a] ++ r)) :
      IsFlatTreeState s →
        IsFlatTreeState (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))
  | juxtapose {w w' : List (Fin n)} (s : Expr S [] w) (s' : Expr S [] w') :
      IsFlatTreeState s → IsFlatTreeState s' → IsFlatTreeState (Expr.tensor s s')

/-- **The shape of the record expression** (for Lemma 15.23): a tree state without grows followed
by a cap system. -/
def FlatRecordShape {S' : CouponSignature n} (e : Expr S' [] []) : Prop :=
  ∃ (w : List (Fin n)) (t : Expr S' [] w) (c : Expr S' w []),
    e = Expr.comp t c ∧ IsFlatTreeState t ∧ IsCapSystem c

end Bend

open Bend

/-! ## The compilation program and the entry program -/

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- **The record compilation with its program** (Lemma 15.18: constructed in polynomial time):
the expression of every input is printed as a token word, and has the flat shape of Theorem 15.20. -/
structure RecordCompilationProgram (ι : D.presentation.field.K →ₐ[ℚ] L.K) (R : RecordDatum L)
    (root : L.K) extends RecordCompilation (period := period) ι R root where
  exprProgram : Program (OddContext D period ι) (List ExprToken) (oddContextBits D period ι)
    tokensBits
  exprProgram_eq : ∀ x, exprProgram.run x = (expr x).tokens
  shape : ∀ x, FlatRecordShape (expr x)

/-- **The entry program of the record** (Section 15): from the token word of a closed
expression over the datum with the flat shape of Theorem 15.20 and a tuple of the right length, the entry
of the record on tuples. -/
structure RecordEntryProgram (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d) where
  program : Program (List ExprToken × List (Fin d)) L.K
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits L)
  correct : ∀ (e : Expr R.signature [] []), FlatRecordShape e →
    ∀ z : Fin (Expr.arity e) → Fin d,
      program.run (e.tokens, List.ofFn z) = Expr.tupleRecord code (R.recordOf laws e) z

/-- The entry field of the odd record evaluation: print the token word of the input's
expression and run the entry program. -/
def entryProgram {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : RecordCompilationProgram (period := period) ι R root) {laws : R.Laws} {d : ℕ}
    {code : R.Perms ↪ Fin d} (E : RecordEntryProgram R laws code) :
    Program (RecordEntryQuery (OddContext D period ι) d) L.K
      (recordEntryQueryBits (oddContextBits D period ι)) (fieldBits L) :=
  E.program.comp
    ((C.exprProgram.comp (projectFirst (oddContextBits D period ι)
        (listBitEncoding (finBitEncoding d)))).fanout
      (projectSecond (oddContextBits D period ι) (listBitEncoding (finBitEncoding d))))

/-- The entry program of a record compilation computes the entry of the compiled expression. -/
theorem entryProgram_run {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : RecordCompilationProgram (period := period) ι R root) {laws : R.Laws} {d : ℕ}
    {code : R.Perms ↪ Fin d} (E : RecordEntryProgram R laws code) (x : OddContext D period ι)
    (z : Fin (compiledArity C.toRecordCompilation x) → Fin d) :
    (entryProgram C E).run (x, List.ofFn z) = compiledRecord C.toRecordCompilation laws code x z := by
  change E.program.run (C.exprProgram.run x, List.ofFn z) = _
  rw [C.exprProgram_eq]
  exact E.correct (C.expr x) (C.shape x) z

/-- **Blocks of labels for the kinds of the record terms** (for Theorem 15.1): the
alphabet `Fin q` of the labels, for every kind index (`Expr.kindIdx`: `0` a slot permutation,
`a.succ` a reader slot of the letter `a`) the size of its block and the block of a code,
injective on codes; at every code tuple where the record of a closed expression is nonzero,
every code is a block of the kind of its position. -/
structure RecordLegKinds (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d) where
  q : ℕ
  hq : 0 < q
  width : Fin (R.letters + 1) → ℕ
  decode : (κ : Fin (R.letters + 1)) → Fin d → Option (Fin (width κ) → Fin q)
  decode_injective : ∀ κ a a' x, decode κ a = some x → decode κ a' = some x → a = a'
  support : ∀ (e : Expr R.signature [] []) (z : Fin (Expr.arity e) → Fin d),
    Expr.tupleRecord code (R.recordOf laws e) z ≠ 0 → ∀ j, ∃ b, decode (Expr.kindAt e j) (z j) = some b

/-- The kinds program of the odd record evaluation: print the token word of the input's
expression and read its kinds. -/
def kindProgramOf {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : RecordCompilationProgram (period := period) ι R root) :
    Program (OddContext D period ι) (List (Fin (R.letters + 1))) (oddContextBits D period ι)
      (listBitEncoding (finBitEncoding (R.letters + 1))) :=
  (kindTokensProgram R.letters).comp C.exprProgram

/-- The kind program of a record compilation computes the kinds of the coupons of the compiled expression. -/
theorem kindProgramOf_run {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : RecordCompilationProgram (period := period) ι R root) (x : OddContext D period ι) :
    (kindProgramOf C).run x = List.ofFn (Expr.kindAt (C.expr x)) := by
  change (kindTokensProgram R.letters).run (C.exprProgram.run x) = _
  rw [C.exprProgram_eq, kindTokensProgram_tokens, Expr.ofFn_kindAt]

end SymPlGH.Evaluation.Odd.Record
