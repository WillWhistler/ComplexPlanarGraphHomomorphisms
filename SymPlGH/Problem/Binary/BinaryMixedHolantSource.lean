module

public import SymPlGH.Problem.Binary.BinaryRegularHolantSource
public import SymPlGH.Problem.Binary.BinaryCSPQueryMap
public import SymPlGH.Encoding.Subtype

/-!
# Exact mixed-arity symmetric Boolean Holant source

A fixed roster assigns a signature to each numbered vertex of a public
plane multigraph. The label word has one entry per vertex, including
isolates. Each labelled signature has exactly the vertex degree as its
arity, with loops contributing two distinct incident ports. The plane
graph and roster proofs carry no bits.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement

/-- The public graph word followed by its ordered numeric vertex labels. -/
abbrev BinaryMixedHolantRaw := PlaneGraphInput × List ℕ

/-- A label readout is total so that malformed words have a precise
validation predicate. -/
def binaryMixedHolantLabel (raw : BinaryMixedHolantRaw)
    (v : Fin raw.1.val.vertices) : ℕ :=
  (raw.2[v.val]?).getD 0

/-- The exact labelled-graph promise, including arity at every isolate
and the occurrence count of a loop. -/
def BinaryMixedHolantValid (E : ExactFieldPresentation)
    (roster : List (Statement.Signature E.K 2))
    (raw : BinaryMixedHolantRaw) : Prop :=
  raw.2.length = raw.1.val.vertices ∧
    ∀ v : Fin raw.1.val.vertices,
      ∃ j : Fin roster.length,
        binaryMixedHolantLabel raw v = j.val ∧
          (raw.1.val.toGraph (Classical.choose raw.1.property)).degree v =
            (roster.get j).arity

/-- A planar mixed-arity Holant instance with proof-erased validation. -/
abbrev BinaryMixedHolantInput (E : ExactFieldPresentation)
    (roster : List (Statement.Signature E.K 2)) :=
  {raw : BinaryMixedHolantRaw // BinaryMixedHolantValid E roster raw}

/-- The roster is symmetric when each of its ordered tables depends only
on Hamming weight. This is a fixed-language condition, not an input test. -/
def BinaryMixedHolantSymmetric (E : ExactFieldPresentation)
    (roster : List (Statement.Signature E.K 2)) : Prop :=
  ∀ j : Fin roster.length, IsBinarySymmetric (roster.get j)

/-- Public bits retain the literal graph word and numeric label list. -/
noncomputable def binaryMixedHolantRawBits :
    SymPlGH.BitEncoding BinaryMixedHolantRaw :=
  SymPlGH.prodBitEncoding ghBits
    (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)

/-- The graph, roster, and arity promises do not add encoded payload. -/
noncomputable def binaryMixedHolantBits
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    SymPlGH.BitEncoding (BinaryMixedHolantInput E roster) :=
  binaryMixedHolantRawBits.restrict (BinaryMixedHolantValid E roster)

/-- The unique labelled table at a vertex. -/
def binaryMixedHolantSignatureAt
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster)
    (v : Fin input.val.1.val.vertices) : Statement.Signature E.K 2 :=
  roster.get (Classical.choose (input.property.2 v))

/-- The arity of the selected table equals the physical incidence degree. -/
theorem binaryMixedHolantSignatureAt_arity
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster)
    (v : Fin input.val.1.val.vertices) :
    (input.val.1.val.toGraph (Classical.choose input.val.1.property)).degree v =
      (binaryMixedHolantSignatureAt E roster input v).arity :=
  (Classical.choose_spec (input.property.2 v)).2

/-- Exact edge-bit contraction of the labelled mixed-arity instance.
The incidence ordering is the graph's native ordered port roster. -/
def binaryMixedHolantValue
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) : E.K := by
  classical
  let G := input.val.1.val.toGraph (Classical.choose input.val.1.property)
  exact ∑ τ : Fin input.val.1.val.edges.length → Fin 2,
    ∏ v : Fin input.val.1.val.vertices,
      (binaryMixedHolantSignatureAt E roster input v).table
        (fun port : Fin (binaryMixedHolantSignatureAt E roster input v).arity =>
          τ (graphFactorEdgeAt G v
            (Fin.cast (binaryMixedHolantSignatureAt_arity E roster input v).symm port)))

end SymPlGH.GHStatement
