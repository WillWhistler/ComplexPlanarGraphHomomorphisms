module

public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.BinaryPlanarCSPDefs

/-!
# A symmetric graph interaction as one ordered binary CSP table

This module gives the raw syntactic conversion and exact sum identity. The
incidence-planarity and encoded machine claims are separate from these facts.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The interaction as one binary signature. -/
def binarySignature {q : ℕ} (P : Presentation q) :
    BinaryPlanarCSP.Statement.Signature P.field.K q where
  arity := 2
  arity_one_or_two := Or.inr rfl
  table x := P.interaction.table (x 0) (x 1)

/-- The binary CSP presentation of a symmetric interaction. -/
def binaryPresentation {q : ℕ} (P : Presentation q) :
    BinaryPlanarCSP.Statement.Presentation q where
  field := P.field
  palette := [binarySignature P]

/-- The binary constraint occurrence of a graph edge. -/
def graphEdgeOccurrence (g : GraphCode) (h : g.Valid)
    (e : Fin g.edges.length) :
    BinaryPlanarCSP.Statement.ConstraintOccurrence g.vertices where
  label := 0
  args := [⟨(g.edges.get e).1, (h e).1⟩,
    ⟨(g.edges.get e).2, (h e).2⟩]

/-- The binary CSP code of a graph: one binary constraint per edge. -/
def graphToBinaryCSPRaw (g : GraphCode) (h : g.Valid) :
    BinaryPlanarCSP.Statement.RawCode where
  variableCount := g.vertices
  constraints := List.ofFn (graphEdgeOccurrence g h)

/-- The binary CSP of a graph has one variable per vertex. -/
@[simp] theorem graphToBinaryCSPRaw_variableCount
    (g : GraphCode) (h : g.Valid) :
    (graphToBinaryCSPRaw g h).variableCount = g.vertices := rfl

/-- The binary CSP of a graph has one constraint per edge. -/
@[simp] theorem graphToBinaryCSPRaw_constraints_length
    (g : GraphCode) (h : g.Valid) :
    (graphToBinaryCSPRaw g h).constraints.length = g.edges.length := by
  simp [graphToBinaryCSPRaw]

/-- The edges of the graph are the constraints of its CSP code. -/
def edgeIndexEquiv (g : GraphCode) (h : g.Valid) :
    Fin g.edges.length ≃ Fin (graphToBinaryCSPRaw g h).constraints.length :=
  finCongr (graphToBinaryCSPRaw_constraints_length g h).symm

/-- The constraint of the binary CSP at the index of edge `e` is the edge occurrence of `e`. -/
theorem graphToBinaryCSPRaw_get
    (g : GraphCode) (h : g.Valid) (e : Fin g.edges.length) :
    (graphToBinaryCSPRaw g h).constraints.get (edgeIndexEquiv g h e) =
      graphEdgeOccurrence g h e := by
  change (List.ofFn (graphEdgeOccurrence g h)).get
    (Fin.cast (graphToBinaryCSPRaw_constraints_length g h).symm e) =
      graphEdgeOccurrence g h e
  rw [List.get_ofFn]
  congr 1

/-- The binary CSP of a valid graph is well formed. -/
theorem graphToBinaryCSPRaw_wellFormed {q : ℕ}
    (P : Presentation q) (g : GraphCode) (h : g.Valid) :
    (graphToBinaryCSPRaw g h).WellFormed (binaryPresentation P).palette := by
  intro c
  obtain ⟨e, rfl⟩ := (edgeIndexEquiv g h).surjective c
  rw [graphToBinaryCSPRaw_get]
  refine ⟨by simp [graphEdgeOccurrence, binaryPresentation], ?_⟩
  simp [graphEdgeOccurrence, binaryPresentation, binarySignature]

end SymPlGH.GHStatement
