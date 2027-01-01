module

public import SymPlGH.Problem.Twin.TwinSplitPlanarOrdering
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Planarity of the twin-splitting vertex-path base

The copied Fisher theorem supplies a plane drawing after replacing
each old vertex by its ordered edge-end path. On a graph without
isolates, that graph is the base of the twin-splitting expansion:
original edges plus `1_tw` vertex paths. This module transfers the
actual drawing through the endpoint renaming.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- Fisher's path-core vertices are exactly the edge ends when the
original graph has no isolates. -/
def fisherCoreEndEquiv {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering) :
    PlanarHom.Fisher.PathCoreVertex o ≃ E × Bool := by
  have hnozero (z : {v : V // o.degree v = 0}) : False :=
    Nat.ne_of_gt (planarHomIncidence_degree_pos hinc o z.1) z.2
  refine {
    toFun := fun x => match x with
      | .inl q => o.darts q
      | .inr z => (hnozero z).elim
    invFun := fun d => .inl (o.darts.symm d)
    left_inv := ?_
    right_inv := ?_
  }
  · intro x
    cases x with
    | inl q => simp
    | inr z => exact (hnozero z).elim
  · intro d
    simp

/-- The Fisher path core, after naming each port by its edge end, is
the first two edge families of the physical twin-splitting graph. -/
theorem fisherCore_relabel_eq_twinBaseGraph {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering) :
    (fromPlanarHomGraph (PlanarHom.Fisher.pathCoreGraph o)).relabel
        (fisherCoreEndEquiv hinc o) (Equiv.refl _) =
      twinBaseGraph (incidencePathOrderingOfPlanarHom hinc o) := by
  apply congrArg₂ MultiGraph.mk
  · funext edge
    cases edge with
    | inl e =>
      change o.darts (o.darts.symm (e, false)) = (e, false)
      exact o.darts.apply_symm_apply _
    | inr path =>
      rcases path with ⟨v, i⟩
      have hsource :
          finCongr (planarHomIncidence_tail_add_one hinc o v)
            i.castSucc = PlanarHom.Fisher.pathSource i := by
        apply Fin.ext
        rfl
      change o.darts ⟨v, PlanarHom.Fisher.pathSource i⟩ =
        (incidencePathOrderingOfPlanarHom hinc o).darts
          ⟨v, i.castSucc⟩
      rw [incidencePathOrderingOfPlanarHom_darts]
      rw [hsource]
  · funext edge
    cases edge with
    | inl e =>
      change o.darts (o.darts.symm (e, true)) = (e, true)
      exact o.darts.apply_symm_apply _
    | inr path =>
      rcases path with ⟨v, i⟩
      have htarget :
          finCongr (planarHomIncidence_tail_add_one hinc o v)
            i.succ = PlanarHom.Fisher.pathTarget i := by
        apply Fin.ext
        rfl
      change o.darts ⟨v, PlanarHom.Fisher.pathTarget i⟩ =
        (incidencePathOrderingOfPlanarHom hinc o).darts
          ⟨v, i.succ⟩
      rw [incidencePathOrderingOfPlanarHom_darts]
      rw [htarget]

/-- A drawing of Fisher's path core yields a drawing of the actual
original-edge and `1_tw`-path base. -/
theorem twinBaseGraph_plane_of_fisher {V E : Type}
    {G : MultiGraph V E}
    (hinc : Function.Surjective (endVertex G))
    (o : (toPlanarHomGraph G).IncidenceOrdering)
    (hpath : (fromPlanarHomGraph
      (PlanarHom.Fisher.pathCoreGraph o)).IsPlane) :
    (twinBaseGraph (incidencePathOrderingOfPlanarHom hinc o)).IsPlane := by
  rw [← fisherCore_relabel_eq_twinBaseGraph hinc o]
  exact hpath.relabel (fisherCoreEndEquiv hinc o) (Equiv.refl _)

end SymPlGH.GHStatement
