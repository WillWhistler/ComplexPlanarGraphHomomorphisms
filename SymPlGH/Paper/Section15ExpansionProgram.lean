module

public import SymPlGH.Paper.Section15ExpansionEveryInstance
public import SymPlGH.Paper.OddWeightEveryInstanceParts
public import SymPlGH.Evaluation.Odd.Record.Entry

/-!
# The expansion of every instance is computed in polynomial time (Lemma 15.7)

The expression of an instance (`instancePieces`) is printed by a polynomial-time program, as the
list of its pieces, each with the tag of its signature (`0` the record datum, `1` the left side,
`2` the right side) and its postfix token word (`Expr.tokens`). For an admitted instance the
token word is printed by the program of the record compilation; for any other instance the
components are written out, and each is printed by the same program if it is admitted and
otherwise as the trunks of its vertices, read off its mark rows.

* `expansionProgram_run` (**Lemma 15.7, the computation**).
* `expansion_everyInstance` (**Lemma 15.7**): the value and the computation together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open scoped BigOperators Classical

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

/-- The encoding of a token. -/
abbrev tokenBits : BitEncoding ExprToken := prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- The encoding of a printed piece: its tag and its token word. -/
abbrev printedPieceBits : BitEncoding (ℕ × List ExprToken) := prodBitEncoding natBitEncoding tokensBits

/-- The encoding of a printed expression. -/
abbrev printedBits : BitEncoding (List (ℕ × List ExprToken)) := listBitEncoding printedPieceBits

/-- The printed form of a piece: the tag of its signature and its token word. -/
def pieceTokens : Piece E → ℕ × List ExprToken
  | .inl e => (0, e.tokens)
  | .inr (.inl e) => (1, e.tokens)
  | .inr (.inr e) => (2, e.tokens)

/-- The tokens of one weight in a trunk: the coupon, then a composition. -/
def letterTokensProgram : Program ℕ (List ExprToken) natBitEncoding tokensBits :=
  (consFramedList tokenBits).comp
    (((constant natBitEncoding natBitEncoding 0).fanout (singletonFramedList natBitEncoding)).fanout
      (constant natBitEncoding tokensBits [((3 : ℕ), ([] : List ℕ))]))

theorem letterTokensProgram_run (k : ℕ) :
    letterTokensProgram.run k = [((0 : ℕ), [k]), ((3 : ℕ), ([] : List ℕ))] := rfl

/-- The token word of the trunk of a vertex from its mark row, for a side with `m` weights. -/
def trunkTokensProgram (m : ℕ) : Program (List ℕ) (List ExprToken) (listBitEncoding natBitEncoding) tokensBits :=
  (appendFramedList tokenBits).comp
    (((appendFramedList tokenBits).comp
        ((constant (listBitEncoding natBitEncoding) tokensBits [((0 : ℕ), [m])]).fanout
          ((flattenFramedList tokenBits).comp (mapFramedList letterTokensProgram)))).fanout
      (constant (listBitEncoding natBitEncoding) tokensBits
        [((0 : ℕ), [m + 1]), ((3 : ℕ), ([] : List ℕ))]))

theorem trunkTokensProgram_run (m : ℕ) (row : List ℕ) :
    (trunkTokensProgram m).run row =
      [((0 : ℕ), [m])] ++ (row.map fun k => [((0 : ℕ), [k]), ((3 : ℕ), ([] : List ℕ))]).flatten ++
        [((0 : ℕ), [m + 1]), ((3 : ℕ), ([] : List ℕ))] := by
  change (_ ++ (List.map letterTokensProgram.run row).flatten) ++ _ = _
  rfl

/-- A tagged trunk. -/
def taggedTrunkProgram (tag m : ℕ) :
    Program (List ℕ) (ℕ × List ExprToken) (listBitEncoding natBitEncoding) printedPieceBits :=
  (constant (listBitEncoding natBitEncoding) natBitEncoding tag).fanout (trunkTokensProgram m)

/-- The printed trunks of all vertices of an instance, read off its mark rows. -/
def vertexPiecesProgram : Program (Instance E) (List (ℕ × List ExprToken)) (instanceBits E) printedBits :=
  let rows := (projectSecond _ _).comp
    ((fieldedCanonicalRecordProgram (recordPresentation D E.ι)).comp (viewProgram E))
  (appendFramedList printedPieceBits).comp
    (((mapFramedList (taggedTrunkProgram 1 (left_weights E).length)).parallel
      (mapFramedList (taggedTrunkProgram 2 (right_weights E).length))).comp rows)

theorem tokens_sideTrunk_eq_run (fields : List (Fin p → E.L.K)) (ks : List (Fin fields.length)) :
    (sideTrunk fields ks).tokens = (trunkTokensProgram fields.length).run (ks.map Fin.val) := by
  rw [tokens_sideTrunk, trunkTokensProgram_run, List.map_map]
  rfl

theorem vertexPiecesProgram_run (y : Instance E) :
    (vertexPiecesProgram E).run y = (vertexPieces E y).map (pieceTokens E) := by
  change ((y.val.publicRecord.2.1).map (taggedTrunkProgram 1 (left_weights E).length).run) ++
    ((y.val.publicRecord.2.2).map (taggedTrunkProgram 2 (right_weights E).length).run) = _
  simp only [FieldedInput.publicRecord, vertexPieces, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext v
    simp only [Function.comp_apply, pieceTokens]
    change ((1 : ℕ), (trunkTokensProgram (left_weights E).length).run _) = _
    rw [← tokens_sideTrunk_eq_run]
  · congr 1
    funext v
    simp only [Function.comp_apply, pieceTokens]
    change ((2 : ℕ), (trunkTokensProgram (right_weights E).length).run _) = _
    rw [← tokens_sideTrunk_eq_run]

variable (C : RecordCompilationProgram (period := period) E.ι E.datum E.root)
  (hC : C.toRecordCompilation = E.compilation)

/-- The printed compiled expression of an admitted context. -/
def compiledPieceProgram :
    Program (OddContext D period E.ι) (List (ℕ × List ExprToken)) (oddContextBits D period E.ι) printedBits :=
  (singletonFramedList printedPieceBits).comp
    ((constant _ natBitEncoding 0).fanout C.exprProgram)

include hC in
theorem compiledPieceProgram_run (x : OddContext D period E.ι) :
    (compiledPieceProgram E C).run x = [pieceTokens E (.inl (E.compilation.expr x))] := by
  change [((0 : ℕ), C.exprProgram.run x)] = _
  rw [C.exprProgram_eq, hC]
  rfl

/-- The printed expression of a component. -/
def partPiecesProgram : Program (Part E) (List (ℕ × List ExprToken)) (partBits E) printedBits :=
  (twoWaySumProgram ((compiledPieceProgram E C).comp (partContextProgram E))
    ((vertexPiecesProgram E).comp ((partView E).comp (Program.eraseSubtype _ _)))).comp (partTag E)

include hC in
theorem partPiecesProgram_run (y : Part E) :
    (partPiecesProgram E C).run y = (partPieces E y.val).map (pieceTokens E) := by
  unfold partPieces
  by_cases h : IsAdmitted E y.val
  · change (twoWaySumProgram _ _).run ((partTag E).run y) = _
    rw [partTag_inl E y h, twoWaySumProgram_run_inl, dif_pos h]
    exact compiledPieceProgram_run E C hC _
  · change (twoWaySumProgram _ _).run ((partTag E).run y) = _
    rw [partTag_inr E y h, twoWaySumProgram_run_inr, dif_neg h]
    exact vertexPiecesProgram_run E y.val

/-- The tag of an instance: admitted, or not. -/
def instanceTag :=
  checkerboardTaggedProgram (Program.identity (instanceBits E)) (admittedTest E)
    (fun x : Instance E => IsAdmitted E x) (fun x => ¬ IsAdmitted E x)
    (fun x => admittedTest_run E x) (fun _ => Classical.em _)

/-- **The program printing the expression of every instance** (Lemma 15.7). -/
def expansionProgram : Program (Instance E) (List (ℕ × List ExprToken)) (instanceBits E) printedBits :=
  (twoWaySumProgram ((compiledPieceProgram E C).comp (contextProgram E))
    (((flattenFramedList printedPieceBits).comp (mapFramedList (partPiecesProgram E C))).comp
      ((partsProgram E).comp (Program.eraseSubtype _ _)))).comp (instanceTag E)

include hC in
/-- **Lemma 15.7, the computation**: the program prints the expression of every instance. -/
theorem expansionProgram_run (x : Instance E) :
    (expansionProgram E C).run x = (instancePieces E x).map (pieceTokens E) := by
  unfold instancePieces
  by_cases h : IsAdmitted E x
  · have tag := checkerboardTaggedProgram_run_inl (Program.identity (instanceBits E)) (admittedTest E)
      (fun x : Instance E => IsAdmitted E x) (fun x => ¬ IsAdmitted E x)
      (fun x => admittedTest_run E x) (fun _ => Classical.em _) x ((admittedTest_run E x).mpr h)
    change (twoWaySumProgram _ _).run ((instanceTag E).run x) = _
    erw [tag, twoWaySumProgram_run_inl]
    rw [dif_pos h]
    exact compiledPieceProgram_run E C hC _
  · have tag := checkerboardTaggedProgram_run_inr (Program.identity (instanceBits E)) (admittedTest E)
      (fun x : Instance E => IsAdmitted E x) (fun x => ¬ IsAdmitted E x)
      (fun x => admittedTest_run E x) (fun _ => Classical.em _) x
      (fun yes => h ((admittedTest_run E x).mp yes))
    change (twoWaySumProgram _ _).run ((instanceTag E).run x) = _
    erw [tag, twoWaySumProgram_run_inr]
    rw [dif_neg h]
    change (((partsProgram E).run x).map (partPiecesProgram E C).run).flatten = _
    rw [partsProgram_exact, List.map_ofFn, List.map_flatten, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact partPiecesProgram_run E C hC (numberedPart E x i)

include hC in
/-- **Lemma 15.7 (the expansion), for every plane instance.** The value of every instance is
`√n^{|E|}` times the value of a closed plane expression over one finite set of tensors (the
record datum and the copying calculus of each side, fixed by the datum and the palette), and a
polynomial-time program prints that expression from the instance. -/
theorem expansion_everyInstance_core :
    ∃ expr : Instance E → List (Piece E),
      (∀ x, instanceValue E x = E.root ^ instanceEdges E x * juxtValue E (expr x)) ∧
      ∃ program : Program (Instance E) (List (ℕ × List ExprToken)) (instanceBits E) printedBits,
        ∀ x, program.run x = (expr x).map (pieceTokens E) :=
  ⟨instancePieces E, instanceValue_eq_juxtValue E, expansionProgram E C,
    expansionProgram_run E C hC⟩

end SymPlGH.Paper.OddWeightEveryInstance
