module

public import SymPlGH.Source.CombinatorialComponents
public import SymPlGH.Source.EmbeddedDiagram

/-!
# Componentwise source predicates for embedded open diagrams

After the ordered boundary is collapsed to the distinguished outer vertex,
an embedded open diagram may still contain several closed components or no
darts at all.  This module lifts `MapCode.HasTotalGenus` to that general
source convention, alongside the connected predicate
`EmbeddedShapeCode.HasGenus`.
-/

@[expose] public section

namespace SymPlGH.Source.EmbeddedShapeCode

/-- Structural embedding validity together with a declared sum of genera
over all nonempty boundary-closed map components. -/
def HasTotalGenus
    (code : EmbeddedShapeCode) (totalGenus : ℕ) : Prop :=
  code.WellFormed ∧
    code.toMapCode.HasTotalGenus totalGenus

/-- Componentwise outer-planarity of a possibly disconnected or empty
embedded open diagram. -/
def IsComponentwiseOuterPlane
    (code : EmbeddedShapeCode) : Prop :=
  code.HasTotalGenus 0

/-- The componentwise total-genus source predicate is decidable. -/
instance instDecidableHasTotalGenus
    (code : EmbeddedShapeCode) (totalGenus : ℕ) :
    Decidable (code.HasTotalGenus totalGenus) := by
  unfold HasTotalGenus
  infer_instance

/-- Componentwise outer-planarity is decidable. -/
instance instDecidableIsComponentwiseOuterPlane
    (code : EmbeddedShapeCode) :
    Decidable code.IsComponentwiseOuterPlane := by
  unfold IsComponentwiseOuterPlane
  infer_instance

end SymPlGH.Source.EmbeddedShapeCode
