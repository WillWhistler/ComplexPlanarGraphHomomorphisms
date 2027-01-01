module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSource
public import SymPlGH.Problem.Binary.BinaryNondegenerateWitness
public import SymPlGH.Source.TwoMatchingConnectedEndpoints

/-!
# Low-arity and degenerate factors in the mixed Boolean roster

In CFGW Theorem 8.1 case, every signature of arity at least three
is a tensor product of unary signatures. We choose those unary factors
once for the fixed roster. At each input vertex the resulting local
weight is either the original table on at most two ports or a product
of independent unary port weights. The two matchings below record the
remaining interaction graph, retaining both incidences of a loop.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Source
open scoped Classical

/-- The exact case condition: a high-arity member carries no
interaction between its ports. -/
def BinaryMixedHolantCaseOne (E : ExactFieldPresentation)
    (roster : List (Statement.Signature E.K 2)) : Prop :=
  ∀ j : Fin roster.length, 3 ≤ (roster.get j).arity →
    IsBinaryDegenerate (roster.get j)

/-- Select one fixed unary factor for each port of each high-arity
roster member. Low-arity factors use unit placeholders. -/
def binaryMixedCaseOneUnary
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (j : Fin roster.length) :
    Fin (roster.get j).arity → Fin 2 → E.K :=
  if h : 3 ≤ (roster.get j).arity then
    Classical.choose (hcase j h)
  else fun _ _ => 1

end SymPlGH.GHStatement
