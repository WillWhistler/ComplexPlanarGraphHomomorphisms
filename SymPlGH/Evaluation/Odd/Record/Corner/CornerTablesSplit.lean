module

public import SymPlGH.Evaluation.Odd.Record.TupleProgram
public import SymPlGH.Evaluation.Odd.Record.ColourSpanningProof

/-!
# The compression of Steps 1–3 given the checking tuples

Lemma 15.24.

The compression program of `CornerTablesProgramL` has two parts. The checking tuples `s_x`, `s_y` come from
the realization condition procedure (`TuplesProgramAt`, proved by `tuplesProgramAt`). The corner
tables, the word of pieces and
the colour codes come from a program that receives the tuples (`CornerTablesFromTuples`): this is the
compression proper of Lemma 15.24, the tree of intervals with the projected bases, the tests by
three-cycles and the restricted actions.

* `cornerTablesProgramL_of_tuples`: the two parts give `CornerTablesProgramL`.
* `physPhaseProgram_of_tablesFromTuples`: **the program of Lemma 15.24 on the read inputs of one top label** from
  the compression given the tuples, the overlap program, the physical identities and the test of the
  actual trees, with the coordinates program (`productValuesProgramAt`), the tuples program and the spanning
  family at the colour alphabet (`colourSpanningIn`) supplied.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits PhysPhaseProgram)
open RecordDatum
open scoped BigOperators

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- The bit encoding of the compressed corner tables. -/
abbrev tabBits (P : PhaseRecipe R laws) :=
  prodBitEncoding
    (prodBitEncoding (listBitEncoding (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding))
      (listBitEncoding (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding)))
    (prodBitEncoding (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding)
      (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding))

/-- **The compression of Lemma 15.24 given the checking tuples** (statement): one program from the
tree input of a gated shaped input of the realization (`inputs`) read at every position, whose word of pieces is live
and whose tree and cup tree are both actual, and two basis tuples of its word of pieces to the compressed corner
tables in a chart over the record field, the word of pieces and the codes of the colour class map, for a corner
projection of the colour class map. -/
def CornerTablesFromTuples (Rl : P.Realizes V E) (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ))
      (((List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) × (List ℕ × List ℕ))
      (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding (tabBits P) (prodBitEncoding NL NL)),
    ∀ x : ShapedInput R, x.gate → x.IsRead → Rl.inputs x → V.LiveWord (Rl.pieceWord x) →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∃ D : V.NMor [] (Rl.pieceWord x),
        (program.run (E.raw x, (wordIdxNats sx, wordIdxNats sy))).2 = ((Rl.pieceWord x).map Fin.val,
          List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i)) ∧
        D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) ∧
        CornerTablesAtL Rl.realization gens bs (Rl.pieceWord x) (V.colourOf _ sx sy) D
          (V.cornerCut D (Rl.treeState x)).1 (V.cornerCut D (Rl.capState x)).1
          (fun α => cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D (blockIdem α))
          (program.run (E.raw x, (wordIdxNats sx, wordIdxNats sy))).1

/-- **The compression from the tuples program and the compression given the tuples.** -/
theorem cornerTablesProgramL_of_tuples (Rl : P.Realizes V E) (gens : List (V.ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (htup : TuplesProgramAt Rl) (htab : CornerTablesFromTuples Rl gens bs blockIdem) :
    CornerTablesProgramL Rl gens bs blockIdem := by
  obtain ⟨tup, htupr⟩ := htup
  obtain ⟨T, hT⟩ := htab
  let RawB := physTreeInputBits (F := E.frame) E.T P.spinors.size
  let tabs := T.comp ((Program.identity RawB).fanout tup)
  refine ⟨(((projectFirst (tabBits P) (prodBitEncoding NL NL)).comp tabs).fanout tup).fanout
      ((projectSecond (tabBits P) (prodBitEncoding NL NL)).comp tabs), fun x hx hr hin hl hact => ?_⟩
  obtain ⟨sx, sy, hrun, hnx, hny⟩ := htupr x hx hr hl
  obtain ⟨D, hcodes, hD, hcorner⟩ := hT x hx hr hin hl hact sx sy
  have htabs : tabs.run (E.raw x) = T.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) := by
    change T.run (E.raw x, tup.run (E.raw x)) = _
    rw [hrun]
  refine ⟨sx, sy, D, ?_, ?_, hnx, hny, hD, ?_⟩
  · change tup.run (E.raw x) = _
    exact hrun
  · change (tabs.run (E.raw x)).2 = _
    rw [htabs, hcodes]
  · change CornerTablesAtL _ _ _ _ _ _ _ _ _ (tabs.run (E.raw x)).1
    rw [htabs]
    exact hcorner

end SymPlGH.Evaluation.Odd.Record
