module

public import SymPlGH.Algorithm.Pfaffian.GaussianSparseMatrix
public import SymPlGH.Algorithm.Pfaffian.BlockExpansion
/-!
# Graphic support of the local-or-wire Gaussian expansion

A colored pairing contributes only when every local pair lies in the
support of the local quadratic form and every wire pair lies in the
support of the cup quadratic form. This holds for arbitrary supplied
support predicates and, concretely, for the signed physical edge lists
compiled into `A+E`. Parallel edges and zero weights cause no problem:
support is a necessary condition, not a nonzero claim.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open Finset
open scoped Classical

/-- An oriented physical edge record supports either endpoint order. -/
def NumericEdgeFitsCell {K : Type}
    (edge : NumericWeightedEdge K)
    (cell : ℕ × ℕ) : Prop :=
  (cell.1 = edge.1.1 ∧ cell.2 = edge.1.2) ∨
    (cell.1 = edge.1.2 ∧ cell.2 = edge.1.1)

/-- A matrix cell is supported by an edge list when some edge of the list has that cell as its
    endpoints. -/
def EdgeListSupports {K : Type}
    (edges : List (NumericWeightedEdge K))
    (cell : ℕ × ℕ) : Prop :=
  ∃ edge ∈ edges, NumericEdgeFitsCell edge cell

/-- A cell not supported by any edge of the list has skew entry zero. -/
theorem numericSkewCell_eq_zero_of_not_support
    {K : Type} [AddCommGroup K]
    (cell : ℕ × ℕ)
    (edges : List (NumericWeightedEdge K))
    (hunsupported : ¬ EdgeListSupports edges cell) :
    numericSkewCell cell edges = 0 := by
  induction edges with
  | nil => simp [numericSkewCell]
  | cons edge rest ih =>
      have hedge : ¬ NumericEdgeFitsCell edge cell := by
        intro h
        exact hunsupported ⟨edge, by simp, h⟩
      have hrest : ¬ EdgeListSupports rest cell := by
        rintro ⟨item, hmem, hfit⟩
        exact hunsupported
          ⟨item, by simp [hmem], hfit⟩
      have hterm : numericSkewEdgeTerm cell edge = 0 := by
        have hf : ¬ (cell.1 = edge.1.1 ∧
            cell.2 = edge.1.2) :=
          fun h => hedge (Or.inl h)
        have hr : ¬ (cell.1 = edge.1.2 ∧
            cell.2 = edge.1.1) :=
          fun h => hedge (Or.inr h)
        simp [numericSkewEdgeTerm, hf, hr]
      simp only [numericSkewCell, List.map_cons,
        List.sum_cons, hterm, zero_add]
      exact ih hrest

end SymPlGH.Algorithm.Pfaffian.Gaussian
