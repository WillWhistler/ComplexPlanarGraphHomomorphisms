module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOneFactors
/-!
# Pointwise case-one roster normal form

A signature of arity zero contributes one scalar. At arity one it
contributes one unary factor; at arity two it contributes one ordered
binary factor. Higher arities contribute the already chosen tensor
product of unary factors. The identities below do not assume symmetry,
so reversing the two ports of a binary factor remains visible.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open scoped Classical BigOperators

/-- The factor carried by a single ordered port. -/
def binaryMixedCaseOnePortFactor
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (j : Fin roster.length)
    (port : Fin (roster.get j).arity) (bit : Fin 2) : E.K :=
  if _h : 3 ≤ (roster.get j).arity then
    binaryMixedCaseOneUnary E roster hcase j port bit
  else if (roster.get j).arity = 1 then
    (roster.get j).table (fun _ => bit)
  else 1

/-- The only scalar factor is the arity-zero table entry. -/
def binaryMixedCaseOneNullaryFactor
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length) : E.K :=
  if _h : (roster.get j).arity = 0 then
    (roster.get j).table (fun _ => 0)
  else 1

end SymPlGH.GHStatement
