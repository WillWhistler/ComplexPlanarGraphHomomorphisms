module

public import SymPlGH.Problem.BooleanBilinearSum
public import SymPlGH.Problem.Spectator.SpectatorTaggedFactor
public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets

/-!
# The open spectator on a tagged graph

Port pins fix the actual spins at distinct exposed vertices. The
interior labels and full tags determine which local spin spaces occur.
The edge pairing on the kernels of the pin reads gives one magnitude
for all nonzero entries of the boundary tensor.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.BooleanBilinear SymPlGH.TwoSorted.Spectator SymPlGH
open scoped Classical BigOperators

noncomputable section

namespace Spectator

/-- Read the spins at a specified subset of vertices. -/
def spinRead {V : Type} (restrict : V → Bool) (ports : V → Prop) :
    (Coordinates restrict → ZMod 2) →ₗ[ZMod 2] ({v // ports v} → Spin) :=
  LinearMap.pi (fun v => spinAt restrict v.val)

end Spectator

namespace CyclicBoundaryGadget

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (G : CyclicBoundaryGadget R period word)

/-- The local spin restrictions read the complete left placement rows. -/
def leftSpectatorRestrict (v : Fin G.graph.val.leftVertices) : Bool :=
  placementRestricted (G.left v)

/-- The local spin restrictions read the complete right placement rows. -/
def rightSpectatorRestrict (v : Fin G.graph.val.rightVertices) : Bool :=
  placementRestricted (G.right v)

private def leftRead := spinRead G.leftSpectatorRestrict (fun v => Sum.inl v ∈ Set.range G.ports)
private def rightRead := spinRead G.rightSpectatorRestrict (fun v => Sum.inr v ∈ Set.range G.ports)

private def leftEnd (e : Fin G.graph.val.edges.length) : Fin G.graph.val.leftVertices :=
  ⟨(G.graph.val.edges.get e).1,(Classical.choose G.graph.property e).1⟩

private def rightEnd (e : Fin G.graph.val.edges.length) : Fin G.graph.val.rightVertices :=
  ⟨(G.graph.val.edges.get e).2,(Classical.choose G.graph.property e).2⟩

end CyclicBoundaryGadget
end
end SymPlGH.TwoSorted
