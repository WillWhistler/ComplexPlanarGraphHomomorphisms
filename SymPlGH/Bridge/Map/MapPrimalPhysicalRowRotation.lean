module

public import SymPlGH.Bridge.Map.MapPrimalRootChargeProduct
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation
public import SymPlGH.Core.Finite.FiniteCyclicRowOffset

/-!
# Cyclic rotation of physical vertex rows

The canonical map factor starts at the least dart of its rotation
orbit. Tree-charge recovery starts after the parent dart at a nonroot
vertex, and at the root dart otherwise. These are cyclic rotations of
one physical vertex row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The first dart in the charge-word order of a physical vertex. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalVertexStart
    (vertex : NumericMapVertex code) : Fin code.dartCount :=
  if vertex = certificate.primal.root then
    certificate.primal.root.val
  else (code.rotationPermutation hwell)
    (certificate.primalParentDart vertex)

/-- The required rotation offset is the first physical dart's index
in the canonical orbit row. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalRotationOffset
    (vertex : NumericMapVertex code) : ℕ :=
  (orbitPortList (code.rotationPermutation hwell)
    vertex.val).idxOf
      (certificate.primalPhysicalVertexStart vertex)

/-- Rotate a tensor's input word back to the canonical start. -/
def cyclicallyRotatedTensor
    {G R : Type} (length offset : ℕ)
    (tensor : List G → R) : List G → R :=
  fun word => tensor (word.rotate (length - offset))

end SymPlGH.Bridge
