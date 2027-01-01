module

public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Problem.Ordered.OrderedDiskConjugation

/-!
# Literal adjacent dressings of an exposed ternary

Each extra label marks a single edge between consecutive
boundary ports. The two edges can be added in sequence.
The conjugate mirror uses the original reflection of the
ternary, with the corresponding conjugate edge labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph Fisher
open scoped Classical Matrix BigOperators

variable {n : ℕ} {C K : Type} [Fintype C] [Field K]

/-- Adding an edge with matrix `edge` between the boundary vertices `pathSource i` and `pathTarget
    i` multiplies the boundary graph value by the entry of `edge` at their pins. -/
theorem boundaryGraphValue_addAdjacentEdge {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (A : E → Matrix C C K) (edge : Matrix C C K)
    (i : Fin (n-1)) (w : C → K) (pins : Fin n → C) :
    boundaryGraphValue (G.withEdge (.inl (pathSource i)) (.inl (pathTarget i)))
      (Sum.elim A (fun _ => edge)) w pins =
      boundaryGraphValue G A w pins * edge (pins (pathSource i)) (pins (pathTarget i)) := by
  simp only [boundaryGraphValue,Fintype.prod_sum_type,Fintype.prod_unique,withEdge,
    Sum.elim_inl,Sum.elim_inr]
  rw [Finset.sum_mul]
  simp only [mul_assoc]

/-- The added edge is an actual occurrence over the given palette. -/
theorem orderedBoundaryTensor_mul_adjacent_actual
    (tables : Set (Matrix C C K)) (f : (Fin n → C) → K) (actual : f ∈ orderedBoundaryGraphValues tables n)
    (i : Fin (n-1)) (edge : Matrix C C K) (allowed : edge ∈ tables) :
    (fun pins => f pins * edge (pins (pathSource i)) (pins (pathTarget i))) ∈
      orderedBoundaryGraphValues tables n := by
  obtain ⟨V,E,_,_,G,⟨D⟩,A,labels,rfl⟩ := actual
  exact ⟨V,E ⊕ Unit,inferInstance,inferInstance,G.withEdge (.inl (pathSource i)) (.inl (pathTarget i)),
    ⟨D.addAdjacentEdge i⟩,Sum.elim A (fun _ => edge),Sum.rec labels (fun _ => allowed),
    (funext (boundaryGraphValue_addAdjacentEdge G A edge i (fun _ => 1))).symm⟩

end SymPlGH
