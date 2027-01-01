module

public import SymPlGH.Problem.Local.LocalPeriodBoundaryRays
public import SymPlGH.Problem.AdjacentPairGraph
public import PlanarHom.PlaneDrawingMap

/-!
# A strict ordered boundary drawing

An ordered half-plane drawing may put private vertices on the
boundary axis. A vertical shift by a nonnegative polynomial fixes
the exposed positions and moves every such private vertex above
the axis. Renumbering the ports retains every occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.HardcoreLogicGadgets
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

variable {V E : Type} {n : ℕ}

/-- Trace the original named ports first and the remaining
vertices in the complementary subtype. -/
def orderedPortVertexEquiv (ports : Fin n ↪ V) :
    Fin n ⊕ {v : V // v ∉ Set.range ports} ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective ports ports.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range ports))

/-- The vertex equivalence sends a port index to its port vertex. -/
@[simp] theorem orderedPortVertexEquiv_inl (ports : Fin n ↪ V) (i : Fin n) :
    orderedPortVertexEquiv ports (.inl i) = ports i := rfl

/-- The ordered port vertex equivalence sends a private vertex to itself. -/
@[simp] theorem orderedPortVertexEquiv_inr (ports : Fin n ↪ V) (v : {v : V // v ∉ Set.range ports}) :
    orderedPortVertexEquiv ports (.inr v) = v.val := rfl

/-- A weak half-plane drawing yields a strict one at the same
axis positions of the ordered ports. -/
theorem exists_strictOrderedBoundaryDrawing {G : PlanarHom.MultiGraph (Fin n ⊕ V) E}
    (d : PlaneDrawing G) (nonnegative : ∀ v, 0 ≤ (d.point v).2)
    (inside : ∀ e t, Inside t → 0 < (d.curve e t).2)
    (axis : ∀ i : Fin n, (d.point (.inl i)).2 = 0)
    (ordered : StrictMono (fun i : Fin n => (d.point (.inl i)).1)) :
    Nonempty (OrderedBoundaryDrawing G) := by
  let lift (x : ℝ) := ∏ i : Fin n, (x - (d.point (.inl i)).1)^2
  have nonnegativeLift (x : ℝ) : 0 ≤ lift x :=
    Finset.prod_nonneg (fun i _ => sq_nonneg _)
  let move : C(Plane,Plane) :=
    ⟨fun x => (x.1,x.2 + lift x.1),by dsimp [lift]; fun_prop⟩
  have injective : Function.Injective move := by
    intro x y eq
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    change x.1 = y.1 at first
    change x.2 + lift x.1 = y.2 + lift y.1 at second
    rw [first] at second
    exact Prod.ext first (add_right_cancel second)
  let transported := mapPlaneDrawing d move injective
  refine ⟨⟨transported,?_,ordered,?_,?_⟩⟩
  · intro i
    change (d.point (.inl i)).2 + lift (d.point (.inl i)).1 = 0
    have vanish : lift (d.point (.inl i)).1 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp only [axis i,vanish,add_zero]
  · intro v
    change 0 < (d.point (.inr v)).2 + lift (d.point (.inr v)).1
    by_cases above : 0 < (d.point (.inr v)).2
    · exact add_pos_of_pos_of_nonneg above (nonnegativeLift _)
    · have onAxis : (d.point (.inr v)).2 = 0 :=
        le_antisymm (le_of_not_gt above) (nonnegative _)
      rw [onAxis,zero_add]
      apply Finset.prod_pos
      intro i _
      apply sq_pos_of_ne_zero
      intro same
      have sameVertex := d.point_injective
        (Prod.ext (sub_eq_zero.mp same) (onAxis.trans (axis i).symm))
      cases sameVertex
  · intro e t ht
    exact add_pos_of_pos_of_nonneg (inside e t ht) (nonnegativeLift _)

/-- Reindex the same plane graph with the exposed vertices
listed first. The edges keep their original occurrence indices. -/
def graphWithOrderedPorts (input : PlaneInput) (ports : Fin n ↪ ShoreVertices input.val) :
    PlanarHom.MultiGraph (Fin n ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports})
      (Fin input.val.edges.length) :=
  (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))).reindex
    (orderedPortVertexEquiv ports).symm (Equiv.refl _)

/-- A plane input with ordered boundary ports has an ordered port drawing. -/
theorem exists_graphWithOrderedPorts_drawing (input : PlaneInput)
    (ports : Fin n ↪ ShoreVertices input.val) (order : input.HasOrderedBoundary ports) :
    Nonempty (OrderedBoundaryDrawing (graphWithOrderedPorts input ports)) := by
  obtain ⟨d,nonnegative,inside,axis,ordered⟩ := order
  let rename := (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))).reindexEquiv
    (orderedPortVertexEquiv ports).symm (Equiv.refl _)
  exact exists_strictOrderedBoundaryDrawing (d.transport rename)
    (fun v => nonnegative (orderedPortVertexEquiv ports v)) inside axis ordered

end SymPlGH.TwoSorted
