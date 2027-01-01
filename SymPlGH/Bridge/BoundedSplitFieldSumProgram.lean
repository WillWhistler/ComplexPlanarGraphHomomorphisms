module

public import SymPlGH.Complexity.Structured.BoundedPositionalSplits
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Statement.FieldArithmeticProgram

/-!
# Costed sums over bounded positional exponent splits

The fixed-dimensional, source-paid split enumerator feeds a retained
field-term client and the fixed-field list-sum program. This
generic composition is a standard TM2 machine whenever its term
client is one. The two-factor constructor below multiplies two
supplied coefficient clients before summing over all valid splits.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

/-- Sum one costed fixed-field term over every distinct accepted
left/right exponent split. The changing bound is unary in the input. -/
noncomputable def boundedSplitFieldSumProgram
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (dimension : ℕ)
    (term : Program
      (Context × (List ℕ × List ℕ)) P.K
      (prodBitEncoding contextEncoding
        (prodBitEncoding
          (listBitEncoding natBitEncoding)
          (listBitEncoding natBitEncoding)))
      P.bitEncoding) :
    Program (Context × (List ℕ × ℕ)) P.K
      (prodBitEncoding contextEncoding
        (prodBitEncoding
          (listBitEncoding natBitEncoding)
          unaryNatBitEncoding))
      P.bitEncoding := by
  let N := listBitEncoding natBitEncoding
  let S := prodBitEncoding N N
  let I := prodBitEncoding N unaryNatBitEncoding
  let context := projectFirst contextEncoding I
  let input := projectSecond contextEncoding I
  let splits := (boundedPositionalSplitsProgram dimension).comp input
  let terms := (retainedWordRow term).comp
    (context.fanout splits)
  exact P.fieldListSum.comp terms

/-- Exact list-sum semantics of the costed split machine. -/
theorem boundedSplitFieldSumProgram_run
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (dimension : ℕ)
    (term : Program
      (Context × (List ℕ × List ℕ)) P.K
      (prodBitEncoding contextEncoding
        (prodBitEncoding
          (listBitEncoding natBitEncoding)
          (listBitEncoding natBitEncoding)))
      P.bitEncoding)
    (context : Context) (target : List ℕ) (bound : ℕ) :
    (boundedSplitFieldSumProgram P contextEncoding dimension term).run
        (context, (target, bound)) =
      (((boundedPositionalSplitsProgram dimension).run
        (target, bound)).map
          (fun split => term.run (context, split))).sum := by
  simp [boundedSplitFieldSumProgram]

/-- A costed two-factor coefficient convolution from two supplied
field-valued coefficient clients. The clients may use fixed palette
data and additional retained context, but their own input encodings
and polynomial-time certificates remain explicit. -/
noncomputable def boundedTwoFactorConvolutionProgram
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (dimension : ℕ)
    (left right : Program (Context × List ℕ) P.K
      (prodBitEncoding contextEncoding
        (listBitEncoding natBitEncoding)) P.bitEncoding) :
    Program (Context × (List ℕ × ℕ)) P.K
      (prodBitEncoding contextEncoding
        (prodBitEncoding
          (listBitEncoding natBitEncoding)
          unaryNatBitEncoding))
      P.bitEncoding := by
  let N := listBitEncoding natBitEncoding
  let S := prodBitEncoding N N
  let T := prodBitEncoding contextEncoding S
  let context : Program (Context × (List ℕ × List ℕ))
      Context T contextEncoding :=
    projectFirst contextEncoding S
  let split : Program (Context × (List ℕ × List ℕ))
      (List ℕ × List ℕ) T S :=
    projectSecond contextEncoding S
  let leftRow := (projectFirst N N).comp split
  let rightRow := (projectSecond N N).comp split
  let leftValue := left.comp (context.fanout leftRow)
  let rightValue := right.comp (context.fanout rightRow)
  let product := P.multiplicationProgram.comp
    (leftValue.fanout rightValue)
  exact boundedSplitFieldSumProgram P contextEncoding
    dimension product

/-- The two-factor machine sums exactly the products of its two
supplied coefficient programs over the distinct accepted splits. -/
theorem boundedTwoFactorConvolutionProgram_run
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (dimension : ℕ)
    (left right : Program (Context × List ℕ) P.K
      (prodBitEncoding contextEncoding
        (listBitEncoding natBitEncoding)) P.bitEncoding)
    (context : Context) (target : List ℕ) (bound : ℕ) :
    (boundedTwoFactorConvolutionProgram P contextEncoding
        dimension left right).run
        (context, (target, bound)) =
      (((boundedPositionalSplitsProgram dimension).run
        (target, bound)).map
          (fun split => left.run (context, split.1) *
            right.run (context, split.2))).sum := by
  rw [boundedTwoFactorConvolutionProgram,
    boundedSplitFieldSumProgram_run]
  simp

end SymPlGH.Bridge
