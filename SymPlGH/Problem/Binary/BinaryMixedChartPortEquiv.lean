module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalPortRoster
public import Mathlib.Data.List.NodupEquivFin

/-!
# Physical ports and their printed chart scope

Every scope entry comes from exactly one physical port at the
vertex. Both ends of a loop are distinct in the equivalence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

set_option backward.isDefEq.respectTransparency false

theorem chartPort_mem_iff (graph : GraphCode) (valid : graph.Valid)
    (v : Fin graph.vertices) (address : ℕ) :
    address ∈ binaryMixedNumericPhysicalPorts v.val graph.edges ↔
      ∃ p : GraphVertexPort (graph.toGraph valid) v, binaryLowDegreePhysicalPortID p.val = address := by
  constructor
  · intro member
    unfold binaryMixedNumericPhysicalPorts at member
    rw [List.mem_append] at member
    rcases member with source | destination
    · rw [binaryMixedNumericSourceScope_eq_typed graph v.val] at source
      obtain ⟨e,inside,rfl⟩ := List.mem_map.mp source
      have endpoint : (graph.edges.get e).1 = v.val :=
        of_decide_eq_true (List.mem_filter.mp inside).2
      refine ⟨⟨.inl e,?_⟩,rfl⟩
      apply Fin.ext
      simpa [graphPortEndpoint,GraphCode.toGraph,List.get_eq_getElem] using endpoint
    · obtain ⟨j,source,rfl⟩ := List.mem_map.mp destination
      rw [binaryMixedNumericTargetScope_eq_typed graph v.val] at source
      obtain ⟨e,inside,rfl⟩ := List.mem_map.mp source
      have endpoint : (graph.edges.get e).2 = v.val :=
        of_decide_eq_true (List.mem_filter.mp inside).2
      refine ⟨⟨.inr e,?_⟩,rfl⟩
      apply Fin.ext
      simpa [graphPortEndpoint,GraphCode.toGraph,List.get_eq_getElem] using endpoint
  · rintro ⟨⟨p,endpoint⟩,rfl⟩
    change graphPortEndpoint (graph.toGraph valid) p = v at endpoint
    change binaryLowDegreePhysicalPortID p ∈ binaryMixedNumericPhysicalPorts v.val graph.edges
    rw [← endpoint]
    exact binaryMixedNumericPhysicalPorts_mem_typed graph valid p

def chartPortAddressEquiv (graph : GraphCode) (valid : graph.Valid)
    (v : Fin graph.vertices) :
    GraphVertexPort (graph.toGraph valid) v ≃
      {id : ℕ // id ∈ binaryMixedNumericPhysicalPorts v.val graph.edges} := by
  let address (p : GraphVertexPort (graph.toGraph valid) v) :=
    (⟨binaryLowDegreePhysicalPortID p.val,(chartPort_mem_iff graph valid v _).mpr ⟨p,rfl⟩⟩ :
      {id : ℕ // id ∈ binaryMixedNumericPhysicalPorts v.val graph.edges})
  apply Equiv.ofBijective address
  constructor
  · intro p q equal
    apply Subtype.ext
    apply (binaryLowDegreePhysicalPortEquiv graph.edges.length).injective
    exact Fin.ext (congrArg Subtype.val equal)
  · intro id
    obtain ⟨p,named⟩ := (chartPort_mem_iff graph valid v id.val).mp id.property
    exact ⟨p,Subtype.ext named⟩

/-- Read the physical port at each position of the printed scope. -/
def binaryMixedChartScopePortEquiv (graph : GraphCode) (valid : graph.Valid)
    (v : Fin graph.vertices) :
    Fin (binaryMixedNumericPhysicalPorts v.val graph.edges).length ≃
      GraphVertexPort (graph.toGraph valid) v :=
  (List.Nodup.getEquiv _ (binaryMixedNumericPhysicalPorts_nodup v.val graph.edges)).trans
    (chartPortAddressEquiv graph valid v).symm

/-- The physical port identifier of the scope port equivalence at `j` is the `j`-th physical port
    of `v`. -/
@[simp] theorem binaryMixedChartScopePortEquiv_id (graph : GraphCode) (valid : graph.Valid)
    (v : Fin graph.vertices) (j : Fin (binaryMixedNumericPhysicalPorts v.val graph.edges).length) :
    binaryLowDegreePhysicalPortID (binaryMixedChartScopePortEquiv graph valid v j).val =
      (binaryMixedNumericPhysicalPorts v.val graph.edges).get j := by
  let slots := List.Nodup.getEquiv _ (binaryMixedNumericPhysicalPorts_nodup v.val graph.edges)
  let address := chartPortAddressEquiv graph valid v
  exact congrArg Subtype.val (address.apply_symm_apply (slots j))

end SymPlGH.GHStatement
