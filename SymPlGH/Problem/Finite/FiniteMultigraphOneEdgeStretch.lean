module

public import SymPlGH.Problem.Finite.FiniteMultigraphSeriesRank
public import Mathlib.Tactic.FinCases

/-!
# A one-edge series stretch, including a loop or a bridge

This is the bounded quotient calculation used to test the general
component-count proof. The edge has an arbitrary source and target,
which may coincide. It is split once, introducing one middle vertex.
-/

@[expose] public section

namespace SymPlGH.Problem.EdgeOccurrenceGraph

variable {V : Type*} [Fintype V]

private abbrev oneMiddle (V : Type*) := SeriesVertex V Unit 1
private abbrev onePathEdge := SeriesEdge Unit 1

private def firstEdge : onePathEdge := ((), 0)
private def middle : oneMiddle V := Sum.inr ((), 0)

/-- With no selected edge occurrences, the generated equivalence
relation is equality, so every vertex is its own component. -/
theorem componentCount_empty {E : Type*} (graph : EdgeOccurrenceGraph V E)
    [Fintype E] :
    graph.componentCount ∅ = Fintype.card V := by
  classical
  have hrelation : ∀ x y : V,
      graph.selectedSetoid ∅ x y → x = y := by
    intro x y h
    induction h with
    | rel _ _ hstep =>
        rcases hstep with ⟨edge, hedge, _, _⟩
        simp at hedge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let equiv : Quotient (graph.selectedSetoid ∅) ≃ V :=
    { toFun := Quotient.lift id hrelation
      invFun := Quotient.mk _
      left_inv := by
        intro component
        induction component using Quotient.inductionOn with
        | _ vertex => rfl
      right_inv := by intro vertex; rfl }
  exact Fintype.card_congr equiv

end SymPlGH.Problem.EdgeOccurrenceGraph
