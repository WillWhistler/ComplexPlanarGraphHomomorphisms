module

public import SymPlGH.Problem.Projecting.ProjectingSpiderGeometricOrder
public import SymPlGH.Problem.Projecting.ProjectingSpiderChainResources

/-!
# Leg lists from geometric host ports

For the bipartite host graph of an incidence, every right-shore trimmed
port is the target end of exactly one edge occurrence. An ordered list
of those ports therefore gives a complete duplicate-free chain leg
order, including vertices with no incident edges.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph

variable {L R E : Type} (I : Incidence L R E)

/-- The oriented two-shore host graph of an incidence. -/
def Incidence.ordinaryHostGraph : PlanarHom.MultiGraph (L ⊕ R) E where
  src e := .inl (I.left e)
  dst e := .inr (I.right e)

variable {d : PlaneDrawing I.ordinaryHostGraph} {r : ℝ} (T : d.Trimming r)

/-- A right-shore port is always the target end of its occurrence. -/
theorem rightPort_true (u : R) (p : T.PortAt (.inr u)) : p.val.2 = true := by
  rcases p with ⟨⟨e,b⟩,hp⟩
  cases b with
  | false =>
      simp [PlanarHom.MultiGraph.PlaneDrawing.Trimming.portVertex,
        Incidence.ordinaryHostGraph] at hp
  | true => rfl

/-- The occurrence at a right-shore port ends at that right vertex. -/
theorem rightPort_edge (u : R) (p : T.PortAt (.inr u)) :
    I.right p.val.1 = u := by
  have hb := rightPort_true I T u p
  have hp := p.property
  have hp' : (Sum.inr (I.right p.val.1) : L ⊕ R) = .inr u := by
    simpa [PlanarHom.MultiGraph.PlaneDrawing.Trimming.portVertex,
      Incidence.ordinaryHostGraph, hb] using hp
  exact Sum.inr_injective hp'

/-- A left-shore port is always the source end of its occurrence. -/
theorem leftPort_false (l : L) (p : T.PortAt (.inl l)) : p.val.2 = false := by
  rcases p with ⟨⟨e,b⟩,hp⟩
  cases b with
  | false => rfl
  | true =>
      simp [PlanarHom.MultiGraph.PlaneDrawing.Trimming.portVertex,
        Incidence.ordinaryHostGraph] at hp

/-- The occurrence at a left-shore port starts at that left vertex. -/
theorem leftPort_edge (l : L) (p : T.PortAt (.inl l)) :
    I.left p.val.1 = l := by
  have hb := leftPort_false I T l p
  have hp := p.property
  have hp' : (Sum.inl (I.left p.val.1) : L ⊕ R) = .inl l := by
    simpa [PlanarHom.MultiGraph.PlaneDrawing.Trimming.portVertex,
      Incidence.ordinaryHostGraph, hb] using hp
  exact Sum.inl_injective hp'

/-- Two right ports with the same occurrence are the same port. -/
theorem rightPortEdge_injective (u : R) :
    Function.Injective (fun p : T.PortAt (.inr u) => p.val.1) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext h
  exact (rightPort_true I T u p).trans (rightPort_true I T u q).symm

variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- Read one leg occurrence from each geometrically ordered right port. -/
def geometricLegs (u : R) : List E :=
  List.ofFn (fun i : Fin (k u) => ((order u) i).val.1)

/-- The geometric leg list at `u` has `k u` legs. -/
@[simp] theorem geometricLegs_length (u : R) :
    (geometricLegs I T k order u).length = k u := by
  simp [geometricLegs]

/-- Geometric leg lists have no repetitions. -/
theorem geometricLegs_nodup (u : R) : (geometricLegs I T k order u).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  exact (order u).injective ((rightPortEdge_injective I T u) h)

/-- An edge lies in the leg list of a right vertex exactly when it is incident to it. -/
theorem mem_geometricLegs_iff (u : R) (e : E) :
    e ∈ geometricLegs I T k order u ↔ I.right e = u := by
  simp only [geometricLegs, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact rightPort_edge I T u ((order u) i)
  · intro he
    let p : T.PortAt (.inr u) := ⟨(e,true), by
      simp [PlanarHom.MultiGraph.PlaneDrawing.Trimming.portVertex,
        Incidence.ordinaryHostGraph, he]⟩
    refine ⟨(order u).symm p, ?_⟩
    have h := (order u).apply_symm_apply p
    exact congrArg (fun x : T.PortAt (.inr u) => x.val.1) h

/-- Every ordered host-port family supplies a valid chain leg order. -/
noncomputable def geometricChainLegOrder : ChainLegOrder I where
  legs := geometricLegs I T k order
  nodup := geometricLegs_nodup I T k order
  mem_iff := mem_geometricLegs_iff I T k order

end SymPlGH.ProjectingSpider

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph
variable {L R E : Type} [Finite L] [Finite R] [Finite E]

end SymPlGH.ProjectingSpider
