module

public import SymPlGH.Problem.Binary.BinaryExceptionalFieldMap

/-!
# The fixed-signature regular Boolean Holant source

A singleton arity-`n` symmetric Holant language is evaluated on
`n`-regular plane multigraphs. This file gives that source an exact
number-field output and the same public input words as the rank-two
GH comparison. The final conditional theorem identifies the precise
regular hardness premise needed to turn the bounded rank-two witness
into public GH Turing hardness. That premise includes the published
Boolean classification, its local normal-form consequences, and a
polynomial-time encoding adapter.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Statement
open PlanarCounting.Statement
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

/-- Contraction of one binary signature at every vertex of a regular
multigraph, with ports ordered by the graph's incidence ordering. -/
def graphRegularBinarySignatureValue
    {K V Ed : Type} [Field K] [Fintype V] [Fintype Ed]
    (G : MultiGraph V Ed) (f : Statement.Signature K 2)
    (hregular : ∀ v : V, G.degree v = f.arity) : K := by
  classical
  exact ∑ τ : Ed → Fin 2,
    ∏ v : V,
      f.table (fun j : Fin f.arity =>
        τ (graphFactorEdgeAt G v (Fin.cast (hregular v).symm j)))

/-- The public regular single-signature problem over a fixed exact
number field. -/
def regularBinarySignatureValue
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) : E.K :=
  graphRegularBinarySignatureValue
    (input.val.val.toGraph (Classical.choose input.val.property))
    f input.property

end SymPlGH.GHStatement
