module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalCoordinateWriter
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.Option

/-!
# Costed one-step Cai–Chen positive-suffix recurrence

The supplied physical packet selects a normalized nonzero row, or
certifies a zero row. A supplied lower-level costed client evaluates
one pivot coordinate. The resulting program sums the normalized row
and multiplies by that pivot value. Its semantic theorem keeps the
`ExactRows` class equations and both client-correctness hypotheses
explicit. This is a one-step constructor, not a class-frame builder
or recursive evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- Execute one positive-suffix recurrence step. On a missing row
packet, an explicit default pivot is queried but multiplied by the
sum of the empty normalized row, so the result is zero. -/
noncomputable def positiveMarginalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))))
    (lower : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (OriginalMarginalRowContext P L) P.K
      (originalMarginalRowContextEncoding P L)
      P.bitEncoding := by
  let E := originalMarginalRowContextEncoding P L
  let F := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding F V
  let filled : Program (OriginalMarginalRowContext P L)
      (Fin d × List P.K) E Pair :=
    (optionGetD Pair (default, [])).comp packet
  let pivot : Program (OriginalMarginalRowContext P L)
      (Fin d) E F :=
    (projectFirst F V).comp filled
  let vector : Program (OriginalMarginalRowContext P L)
      (List P.K) E V :=
    (projectSecond F V).comp filled
  let pivotValue : Program (OriginalMarginalRowContext P L)
      P.K E P.bitEncoding :=
    lower.comp ((Program.identity E).fanout pivot)
  let vectorSum : Program (OriginalMarginalRowContext P L)
      P.K E P.bitEncoding :=
    P.fieldListSum.comp vector
  exact P.multiplicationProgram.comp
    (pivotValue.fanout vectorSum)

/-- One positive marginal step runs the lower program on the context together with the packet's
    output. -/
@[simp] theorem positiveMarginalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))))
    (lower : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (context : OriginalMarginalRowContext P L) :
    (positiveMarginalStepProgram P L default packet lower).run
      context =
        lower.run (context,
          (packet.run context).getD (default, []) |>.1) *
          ((packet.run context).getD (default, []) |>.2).sum := by
  simp [positiveMarginalStepProgram]

end SymPlGH.Problem.CaiChen
