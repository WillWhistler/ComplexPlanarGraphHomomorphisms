module

public import SymPlGH.Problem.Projecting.ProjectingSpiderRightIncidence

/-!
# Exact graph after port-path identification

Keep only the right-patch triangle edges and identify assembled vertices
along the host middle edges and left radial stars. The resulting multigraph
is exactly the official chain graph after an explicit edge reindexing.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph PlanarCounting.Statement

variable {L R E : Type} [Fintype R] (I : Incidence L R E)
variable {d : PlanarHom.MultiGraph.PlaneDrawing I.ordinaryHostGraph}
  {r : ℝ} (T : d.Trimming r)
variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- Reindex every actual right-patch triangle side by the official chain
triangle and side labels. -/
noncomputable def rightPatchEdgeEquiv :
    (Σ u : R, LocalStripEdge (k u)) ≃
      ChainTriangle (geometricLegs I T k order) × Fin 3 where
  toFun x := rightPatchEdge I T k order x.1 x.2
  invFun x := ⟨x.1.1,
    (Fin.cast (congrArg (fun n : ℕ => n - 1)
      (geometricLegs_length I T k order x.1.1)) x.1.2, x.2)⟩
  left_inv := by
    rintro ⟨u,t,s⟩
    simp [rightPatchEdge]
    apply Fin.ext
    rfl
  right_inv := by
    rintro ⟨⟨u,t⟩,s⟩
    simp [rightPatchEdge]

/-- The quotient incidence of the retained right-patch edges. -/
noncomputable def collapsedSpiderGraph :
    PlanarHom.MultiGraph (ChainVertex L (geometricLegs I T k order))
      (Σ u : R, LocalStripEdge (k u)) where
  src a := collapsedVertex I T k order
    ((T.assembledGraph (MixedPatchPrivate k) (MixedPatchEdge T k)
      (mixedPatch T k order)).src (.inr ⟨.inr a.1,a.2⟩))
  dst a := collapsedVertex I T k order
    ((T.assembledGraph (MixedPatchPrivate k) (MixedPatchEdge T k)
      (mixedPatch T k order)).dst (.inr ⟨.inr a.1,a.2⟩))

/-- Exact incidence equality with the official chain graph. -/
theorem collapsedSpiderGraph_reindex_eq_chainGraph :
    (collapsedSpiderGraph I T k order).reindex (Equiv.refl _)
      (rightPatchEdgeEquiv I T k order) =
    toPlanarHomGraph (chainGraph I (geometricLegs I T k order)) := by
  apply congrArg₂ PlanarHom.MultiGraph.mk
  · funext a
    obtain ⟨x,rfl⟩ := (rightPatchEdgeEquiv I T k order).surjective a
    exact collapsed_right_src I T k order x.1 x.2
  · funext a
    obtain ⟨x,rfl⟩ := (rightPatchEdgeEquiv I T k order).surjective a
    exact collapsed_right_dst I T k order x.1 x.2

end SymPlGH.ProjectingSpider
