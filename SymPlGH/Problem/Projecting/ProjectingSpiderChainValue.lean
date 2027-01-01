module

public import SymPlGH.Problem.Projecting.ProjectingSpiderOrderedValue

/-!
# Edge and unary weights on the spider-chain graph

The two edges incident to the internal corner carry `H`; the edge
between the other corners carries its complex conjugate. The unary
`Gg` lies on the first internal vertex, on the lone left neighbour at
degree one, or on an isolated internal vertex at degree zero.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement
open scoped BigOperators Classical

noncomputable section

variable {L R E : Type}
variable (I : Incidence L R E) (legs : R → List E)

/-- The output vertex carrying a right-vertex field after replacement. -/
def chainUnaryVertex (r : R) : ChainVertex L legs :=
  if hsingle : (legs r).length = 1 then
    Sum.inl (I.left ((legs r).get ⟨0, by omega⟩))
  else
    Sum.inr ⟨r, ⟨0, by
      unfold chainInternalCount
      by_cases hempty : (legs r).length = 0
      · simp [hempty]
      · simp [hempty]
        omega⟩⟩

/-- Edge occurrence one is conjugated; occurrences zero and two carry
the original matrix. -/
def chainEdgeWeight {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℂ)
    (colour : ChainVertex L legs → Fin q)
    (edge : ChainTriangle legs × Fin 3) : ℂ :=
  if edge.2 = 1 then
    star (H (colour ((chainGraph I legs).src edge))
      (colour ((chainGraph I legs).dst edge)))
  else
    H (colour ((chainGraph I legs).src edge))
      (colour ((chainGraph I legs).dst edge))

/-- The three graph edges reproduce the physical triangle weight for
a symmetric matrix, including when two corners coincide. -/
theorem chainTriangle_edgeProduct {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (colour : ChainVertex L legs → Fin q)
    (t : ChainTriangle legs) :
    (∏ e : Fin 3, chainEdgeWeight I legs H colour (t, e)) =
      physicalTriangle H
        (colour (chainCorner I legs t 0))
        (colour (chainCorner I legs t 1))
        (colour (chainCorner I legs t 2)) := by
  simp only [Fin.prod_univ_three]
  unfold chainEdgeWeight physicalTriangle chainGraph triangleGraph
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  simp [h01, h12, h20, hsymm]
  ring

/-- The product over all output edge occurrences factors by triangles. -/
theorem chainGraph_edgeProduct {q : ℕ}
    [Fintype R]
    (H : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (colour : ChainVertex L legs → Fin q) :
    (∏ edge : ChainTriangle legs × Fin 3,
      chainEdgeWeight I legs H colour edge) =
      ∏ t : ChainTriangle legs,
        physicalTriangle H
          (colour (chainCorner I legs t 0))
          (colour (chainCorner I legs t 1))
          (colour (chainCorner I legs t 2)) := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro t _
  exact chainTriangle_edgeProduct I legs H hsymm colour t

variable [Fintype R]

/-- The graph contribution with the original left colours fixed. -/
def chainFixedLeftValue {q : ℕ} [Fintype L]
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : R → Fin q → ℂ)
    (x : L → Fin q) : ℂ :=
  ∑ y : (Σ r : R, Fin (chainInternalCount legs r)) → Fin q,
    (∏ edge : ChainTriangle legs × Fin 3,
      chainEdgeWeight I legs H (Sum.elim x y) edge) *
      (∏ r : R,
        transformedUnary G (g r)
          ((Sum.elim x y) (chainUnaryVertex I legs r)))

end
end SymPlGH.ProjectingSpider
