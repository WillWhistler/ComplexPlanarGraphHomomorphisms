module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPUnderlyingGraph
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Canonical numbering of binary constraint occurrences

The order is inherited from the public constraint list. This numbering
is determined by the input code and can be implemented by one scan.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

/-- The binary constraint occurrences of a code, in order. -/
def RawCode.binaryOccurrences (code : RawCode) :
    List (BinaryOccurrence code) :=
  (List.finRange code.constraints.length).filterMap fun c =>
    if h : (code.constraints.get c).args.length = 2 then
      some ⟨c, h⟩
    else none

/-- A public graph code with one edge for each binary occurrence, in
the source constraint order. Unary occurrences contribute no edge. -/
def RawCode.binaryGraphCode (code : RawCode) : GraphCode where
  vertices := code.variableCount
  edges := code.binaryOccurrences.map fun occurrence =>
    ((code.binaryEndpoint occurrence false).val,
      (code.binaryEndpoint occurrence true).val)

/-- The binary graph has one edge per binary occurrence. -/
@[simp] theorem RawCode.binaryGraphCode_edges_length (code : RawCode) :
    code.binaryGraphCode.edges.length = code.binaryOccurrences.length := by
  simp [RawCode.binaryGraphCode]

end BinaryPlanarCSP.Statement
