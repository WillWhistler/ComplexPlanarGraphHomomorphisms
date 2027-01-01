module

public import SymPlGH.Problem.Projecting.ProjectingSpiderGeometricLegOrder
public import SymPlGH.Problem.Projecting.ProjectingSpiderPrivateCount

/-!
# Collapsing host-port paths in the spider assembly

The collapsed vertex map identifies both ports of each retained host edge
and each left radial star with its original left endpoint. Right private
vertices are indexed by the official chain graph.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph

variable {L R E : Type} [Fintype R] (I : Incidence L R E)
variable {d : PlaneDrawing I.ordinaryHostGraph} {r : ℝ} (T : d.Trimming r)

variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- The vertex identification induced by contracting star and middle paths. -/
noncomputable def collapsedVertex :
    ((E × Bool) ⊕ Σ v : L ⊕ R, MixedPatchPrivate k v) →
      ChainVertex L (geometricLegs I T k order)
  | .inl (e, _) => .inl (I.left e)
  | .inr ⟨.inl l, _⟩ => .inl l
  | .inr ⟨.inr u, w⟩ =>
      .inr ⟨u, fullSpiderPrivateChainEquiv
        (geometricLegs I T k order) u (k u)
        (geometricLegs_length I T k order u) w⟩

end SymPlGH.ProjectingSpider
