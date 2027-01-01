module

public import SymPlGH.Diagram.OrderedGadget
public import SymPlGH.Source.DisjointUnionGenus

/-!
# Planarity of juxtaposed open gadgets

When both boundary blocks are nonempty, concatenation joins their canonical
boundary cycles. An empty block leaves the other cycle intact. In all cases
the union has the sum of the componentwise genera of its inputs.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Juxtaposition preserves componentwise outer-planarity for all typed
external-port counts. -/
theorem juxtapose_isComponentwiseOuterPlane
    {m n : ℕ}
    (first : OrderedGadget R domainCardinality m)
    (second : OrderedGadget R domainCardinality n)
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.juxtapose second).IsComponentwiseOuterPlane := by
  exact Source.ShapeCode.disjointUnion_isComponentwiseOuterPlane
    first.shape second.shape first.wellFormed second.wellFormed
    hfirst hsecond

end SymPlGH.Diagram.OrderedGadget
