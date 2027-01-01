module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOccurrenceRowProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Paid edge-port scope in arbitrary fixed product coordinates

For a fixed finite abelian group presentation with `r` cyclic
factors, the two endpoints of a graph edge occupy the ordered scope

`first*r, ..., first*r+r-1, second*r, ..., second*r+r-1`.

The standard-TM2 writer uses only the two binary endpoint indices and
the construction-time constant `r`. Equal endpoints remain two
physical blocks. This is the source-coordinate input to a later fixed
local q/B table compiler; no extension of a quadratic phase from the
encoded subgroup to the full common-modulus group is assumed here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFixedProductGraphEdgeScope := natBitEncoding
abbrev Pair_finiteNetworkFixedProductGraphEdgeScope := prodBitEncoding N_finiteNetworkFixedProductGraphEdgeScope N_finiteNetworkFixedProductGraphEdgeScope
abbrev FiniteNetworkFixedProductGraphEdgeScope.LN := listBitEncoding N_finiteNetworkFixedProductGraphEdgeScope
open FiniteNetworkFixedProductGraphEdgeScope

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- Both endpoint factor blocks in the source edge's original order. -/
def graphEdgeFactorScope (first second : ℕ) : List ℕ :=
  ((List.range C.factorCount).map fun factor =>
      C.variableIndex first factor) ++
    ((List.range C.factorCount).map fun factor =>
      C.variableIndex second factor)

/-- Source-paid two-block scope writer. The fixed factor list is a
construction-time constant; the two runtime endpoint indices are
processed by the costed affine-product variable-index
arithmetic. -/
noncomputable def graphEdgeFactorScopeProgram :
    Program (ℕ × ℕ) (List ℕ) Pair_finiteNetworkFixedProductGraphEdgeScope LN := by
  let factors : Program (ℕ × ℕ) (List ℕ) Pair_finiteNetworkFixedProductGraphEdgeScope LN :=
    constant Pair_finiteNetworkFixedProductGraphEdgeScope LN (List.range C.factorCount)
  let first : Program (ℕ × ℕ) ℕ Pair_finiteNetworkFixedProductGraphEdgeScope N_finiteNetworkFixedProductGraphEdgeScope :=
    projectFirst N_finiteNetworkFixedProductGraphEdgeScope N_finiteNetworkFixedProductGraphEdgeScope
  let second : Program (ℕ × ℕ) ℕ Pair_finiteNetworkFixedProductGraphEdgeScope N_finiteNetworkFixedProductGraphEdgeScope :=
    projectSecond N_finiteNetworkFixedProductGraphEdgeScope N_finiteNetworkFixedProductGraphEdgeScope
  let factorRow : Program (ℕ × List ℕ) (List ℕ)
      (prodBitEncoding N_finiteNetworkFixedProductGraphEdgeScope LN) LN :=
    retainedWordRow (affineProductVariableIndexProgram
      C.factorCount)
  let firstBlock : Program (ℕ × ℕ) (List ℕ) Pair_finiteNetworkFixedProductGraphEdgeScope LN :=
    factorRow.comp (first.fanout factors)
  let secondBlock : Program (ℕ × ℕ) (List ℕ) Pair_finiteNetworkFixedProductGraphEdgeScope LN :=
    factorRow.comp (second.fanout factors)
  exact (appendFramedList N_finiteNetworkFixedProductGraphEdgeScope).comp
    (firstBlock.fanout secondBlock)

/-- The edge scope program computes the factor scope of an edge. -/
@[simp] theorem graphEdgeFactorScopeProgram_run
    (first second : ℕ) :
    C.graphEdgeFactorScopeProgram.run (first, second) =
      C.graphEdgeFactorScope first second := by
  simp [graphEdgeFactorScopeProgram,
    graphEdgeFactorScope,
    affineProductVariableIndexProgram_run,
    variableIndex]

/-- The source-paid ordered scope table for a framed edge list.
Parallel edges and loops remain distinct entries. -/
noncomputable def graphEdgeFactorScopesProgram :
    Program (List (ℕ × ℕ)) (List (List ℕ))
      (listBitEncoding Pair_finiteNetworkFixedProductGraphEdgeScope) (listBitEncoding LN) :=
  mapFramedList C.graphEdgeFactorScopeProgram

/-- The edge scopes program computes the factor scope of each edge. -/
@[simp] theorem graphEdgeFactorScopesProgram_run
    (edges : List (ℕ × ℕ)) :
    C.graphEdgeFactorScopesProgram.run edges =
      edges.map fun edge =>
        C.graphEdgeFactorScope edge.1 edge.2 := by
  simp [graphEdgeFactorScopesProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
