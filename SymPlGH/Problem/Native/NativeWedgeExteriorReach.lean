module

public import SymPlGH.Problem.Native.NativeWedgeAdjacentReturn
public import SymPlGH.Problem.Native.NativeRetainedHostPaths

/-!
# The return through an actual connected selection of old tiles
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W}

namespace HostSocketLink

local notation "Owner" => fun (p : W × Bool) => (A.ends.symm p).1

variable (body : SelectedSubgraph A.tileConnectorGraph)

end HostSocketLink
end SymPlGH.TwoSorted.NativeSeamPlacement
