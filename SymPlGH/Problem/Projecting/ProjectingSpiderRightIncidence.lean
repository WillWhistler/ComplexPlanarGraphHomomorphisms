module

public import SymPlGH.Problem.Projecting.ProjectingSpiderCollapseMap
public import SymPlGH.Problem.Projecting.ProjectingSpiderPrivateCount
public import SymPlGH.Problem.Projecting.ProjectingSpiderLocalStripBridge
/-!
# Right spider edges under port-path collapse

After identifying each host port with its left endpoint, every actual
right-patch triangle edge has the source and target of the corresponding
edge of the official chain graph. The proof keeps triangle and edge-side
occurrences distinct, including repeated left neighbours.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph PlanarCounting.Statement

variable {L R E : Type} [Fintype R] (I : Incidence L R E)
variable {d : PlanarHom.MultiGraph.PlaneDrawing I.ordinaryHostGraph}
  {r : ℝ} (T : d.Trimming r)
variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- Reindex one right-patch edge as an official chain triangle side. -/
noncomputable def rightPatchEdge (u : R) (e : LocalStripEdge (k u)) :
    ChainTriangle (geometricLegs I T k order) × Fin 3 :=
  (⟨u, Fin.cast (congrArg (fun n : ℕ => n - 1)
    (geometricLegs_length I T k order u)).symm e.1⟩,e.2)

omit [Fintype R] in
/-- Each full patch edge starts at the image of its local strip corner. -/
theorem fullPatch_src (u : R) (e : LocalStripEdge (k u)) :
    (fullSpiderPatchGraph T (.inr u) (k u) (order u)).src e =
      fullSpiderVertexMap T (.inr u) (k u)
        ((Equiv.sumCongr (order u) (Equiv.refl _))
          (localStripCorner (k u) e.1 e.2)) := by
  rfl

/-- The collapsed source is the official chain source. -/
theorem collapsed_right_src (u : R) (e : LocalStripEdge (k u)) :
    collapsedVertex I T k order
      ((T.assembledGraph (MixedPatchPrivate k) (MixedPatchEdge T k)
        (mixedPatch T k order)).src (.inr ⟨.inr u,e⟩)) =
    (chainGraph I (geometricLegs I T k order)).src
      (rightPatchEdge I T k order u e) := by
  rcases e with ⟨t,s⟩
  fin_cases s <;>
    simp [fullPatch_src, collapsedVertex, rightPatchEdge,
      chainGraph, triangleGraph, chainCorner, chainInner, chainFirst,
      chainSecond, localStripCorner, localStripNext,
      PlanarHom.MultiGraph.PlaneDrawing.Trimming.assembledGraph,
      PlanarHom.MultiGraph.PlaneDrawing.Trimming.embedPatchVertex,
      mixedPatch, fullSpiderVertexMap, geometricLegs]
  case «0» =>
    have hne : k u ≠ 0 := by
      have ht := t.isLt
      omega
    apply Fin.ext
    exact (fullSpiderPrivateChainEquiv_inl
      (geometricLegs I T k order) u (k u)
      (geometricLegs_length I T k order u) hne t).trans rfl
  case «1» =>
    congr 1
  case «2» =>
    split_ifs with h1 h2 h3
    all_goals
      have hv : (Fin.cast (congrArg (fun n : ℕ => n - 1)
        (geometricLegs_length I T k order u)).symm t).val = t.val := rfl
      try (exfalso; apply h2; change t.val + 1 < k u - 1; exact h1)
      try (exfalso; apply h1; change t.val + 1 < k u - 1 at h3; exact h3)
    all_goals dsimp only [Sum.map, Sum.elim, Function.comp_apply, id_eq]
    · have hne : k u ≠ 0 := by
        have ht := t.isLt
        omega
      congr 2
      apply Fin.ext
      exact (fullSpiderPrivateChainEquiv_inl
        (geometricLegs I T k order) u (k u)
        (geometricLegs_length I T k order u) hne
        ⟨t.val + 1, h1⟩).trans rfl
    · congr 1

/-- The collapsed target is the official chain target. -/
theorem collapsed_right_dst (u : R) (e : LocalStripEdge (k u)) :
    collapsedVertex I T k order
      ((T.assembledGraph (MixedPatchPrivate k) (MixedPatchEdge T k)
        (mixedPatch T k order)).dst (.inr ⟨.inr u,e⟩)) =
    (chainGraph I (geometricLegs I T k order)).dst
      (rightPatchEdge I T k order u e) := by
  have h := collapsed_right_src I T k order u (e.1,e.2+1)
  convert h using 1 <;> rfl

end SymPlGH.ProjectingSpider
