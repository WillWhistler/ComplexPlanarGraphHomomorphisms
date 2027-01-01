module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Scaling a witnessed sample-weight row

A compact pivot row stores a short list of genuine sample labels and
exact-field weights. This standard-TM2 program scales every weight by
one fixed-field factor while copying each label verbatim. It is the
coefficient-update kernel of a costed witnessed pivot reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- One label/weight pair with the scalar retained as physical input. -/
noncomputable def fieldWeightedPairScaleProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :
    Program (P.K × (A × P.K)) (A × P.K)
      (prodBitEncoding P.bitEncoding
        (prodBitEncoding labelEncoding P.bitEncoding))
      (prodBitEncoding labelEncoding P.bitEncoding) := by
  let Pair := prodBitEncoding labelEncoding P.bitEncoding
  let Input := prodBitEncoding P.bitEncoding Pair
  let factor := projectFirst P.bitEncoding Pair
  let pair := projectSecond P.bitEncoding Pair
  let label := (projectFirst labelEncoding P.bitEncoding).comp pair
  let weight := (projectSecond labelEncoding P.bitEncoding).comp pair
  let scaled := P.multiplicationProgram.comp
    (factor.fanout weight)
  exact label.fanout scaled

/-- The pair scale program multiplies a weight by the factor. -/
@[simp] theorem fieldWeightedPairScaleProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A)
    (factor : P.K) (label : A) (weight : P.K) :
    (fieldWeightedPairScaleProgram P labelEncoding).run
        (factor, (label, weight)) =
      (label, factor * weight) := by
  simp [fieldWeightedPairScaleProgram]

/-- Scale a whole physical witnessed row in its existing sample
order. The generic retained-word map accounts for the repeated
factor, label bytes and field multiplication costs. -/
noncomputable def fieldWeightedRowScaleProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :
    Program (P.K × List (A × P.K))
      (List (A × P.K))
      (prodBitEncoding P.bitEncoding
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))
      (listBitEncoding
        (prodBitEncoding labelEncoding P.bitEncoding)) :=
  retainedWordRow (fieldWeightedPairScaleProgram P labelEncoding)

/-- The row scale program multiplies all weights by the factor. -/
@[simp] theorem fieldWeightedRowScaleProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A)
    (factor : P.K) (weights : List (A × P.K)) :
    (fieldWeightedRowScaleProgram P labelEncoding).run
        (factor, weights) =
      weights.map fun pair => (pair.1, factor * pair.2) := by
  simp [fieldWeightedRowScaleProgram]

end SymPlGH.Bridge
