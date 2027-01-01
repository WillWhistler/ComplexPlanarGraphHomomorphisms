module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentRank

/-!
# Planar cycle-cut duality with several components

The connected cycle-cut theorem needs one root in each of two
endpoint graphs. The component-rank formula removes that choice.
When the vertex and face endpoint graphs have the same component
count and satisfy the componentwise planar Euler equation, their
face-cut space is exactly the kernel of vertex incidence.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {V F E : Type*}
variable [Fintype V] [Fintype F] [Fintype E]
variable [DecidableEq V] [DecidableEq F]

/-- Componentwise Euler count and local boundary cancellation make
every vertex-even edge vector a face cut. -/
theorem faceCutRange_eq_vertexCycleKernel_of_componentEuler
    (vertexSource vertexTarget : E → V)
    (faceSource faceTarget : E → F)
    (hcomponents :
      Fintype.card (EndpointComponent vertexSource vertexTarget) =
        Fintype.card (EndpointComponent faceSource faceTarget))
    (hboundary : ∀ faceBit : F → ZMod 2,
      edgeParityMap vertexSource vertexTarget
        (endpointCutMap faceSource faceTarget faceBit) = 0)
    (hEuler : Fintype.card V + Fintype.card F =
      Fintype.card E +
        2 * Fintype.card
          (EndpointComponent vertexSource vertexTarget)) :
    LinearMap.range (endpointCutMap faceSource faceTarget) =
      LinearMap.ker (edgeParityMap vertexSource vertexTarget) := by
  have hle : LinearMap.range (endpointCutMap faceSource faceTarget) ≤
      LinearMap.ker (edgeParityMap vertexSource vertexTarget) := by
    rintro edgeBit ⟨faceBit, rfl⟩
    exact hboundary faceBit
  have hfaceRank :=
    finrank_endpointCutRange_add_componentCount_eq_card
      faceSource faceTarget
  have hvertexRank :=
    finrank_edgeParityRange_add_componentCount_eq_card
      vertexSource vertexTarget
  letI : DivisionRing (ZMod 2) := (ZMod.instField 2).toDivisionRing
  letI : AddCommGroup (ZMod 2) := (ZMod.instField 2).toDivisionRing.toAddCommGroup
  letI : Module (ZMod 2) (ZMod 2) :=
    @Semiring.toModule (ZMod 2) (ZMod.instField 2).toDivisionRing.toSemiring
  letI : Module (ZMod 2) (E → ZMod 2) := inferInstance
  letI : Module (ZMod 2) (V → ZMod 2) := inferInstance
  have hnullity :=
    (edgeParityMap vertexSource vertexTarget).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hnullity
  apply Submodule.eq_of_le_of_finrank_eq hle
  omega

end
end SymPlGH.Algorithm.Pfaffian
