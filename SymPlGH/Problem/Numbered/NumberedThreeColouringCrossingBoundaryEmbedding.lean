module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumListFaceStep

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalDisjointTablesProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinProgram
public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanCrossoverGuards

/-!
# Initial exterior boundary embedding for physical crossing blocks

Each guarded crossing has a proved 24-dart exterior face cycle. The
numeric disjoint-sum face-step theorem transports that cycle into its
740-dart interval in the literal forest, including arbitrary later
crossing and marked-prism blocks.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open SymPlGH.Source
open SymPlGH.Problem.Potts
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram

/-- The outer dart at a position of a crossing block. -/
def crossingOuterDart
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (position : Fin 24) :
    Fin (literalCellForestCode requests).dartCount :=
  ⟨740 * index.val + (booleanCrossGuardedOuterFaceWalk position).val, by
    have hcount : (literalCellForestCode requests).dartCount =
        740 * requests.length +
          330 * (requests.filter fun request => request.2).length := by
      simpa [printedDartBudget, cellTables] using
        literalCellForestCode_dartCount requests
    have hlocal := (booleanCrossGuardedOuterFaceWalk position).isLt
    omega⟩

/-- The outer dart at a position of the `index`-th crossing block is `740 * index` plus the
    position's dart in the guarded outer face walk. -/
@[simp] theorem crossingOuterDart_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (position : Fin 24) :
    (crossingOuterDart requests index position).val =
      740 * index.val +
        (booleanCrossGuardedOuterFaceWalk position).val := rfl

/-- The signal corner on a side of a crossing block. -/
def crossingSignalCorner
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (literalCellForestCode requests).dartCount :=
  ⟨740 * index.val + (guardedCrossingSignalPredecessor side).val, by
    have hcount : (literalCellForestCode requests).dartCount =
        740 * requests.length +
          330 * (requests.filter fun request => request.2).length := by
      simpa [printedDartBudget, cellTables] using
        literalCellForestCode_dartCount requests
    have hlocal := (guardedCrossingSignalPredecessor side).isLt
    omega⟩

/-- The signal corner of a side in the `index`-th crossing block is `740 * index` plus the signal
    predecessor dart of that side. -/
@[simp] theorem crossingSignalCorner_val
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    (crossingSignalCorner requests index side).val =
      740 * index.val +
        (guardedCrossingSignalPredecessor side).val := rfl

end SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
