/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedContextualGadgetSemantics.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.TypedContextualGadgetSemantics
public import PlanarHom.TypedYFamilyTransport

/-!
# Literal right-shore gadget sum

The private vertices tagged on the right range over exactly the right
colour block. The boundary colours are on that block in the theorem;
no assumption is made about the values at other boundary colours.
-/

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators
namespace PlanarHom.TypedBipartiteContext

local instance (priority := 10000) yGadgetDecEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

open PlanarHom.PrescribedDomains
open PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteSpectral

variable {x y p e bt : ℕ}

end PlanarHom.TypedBipartiteContext
