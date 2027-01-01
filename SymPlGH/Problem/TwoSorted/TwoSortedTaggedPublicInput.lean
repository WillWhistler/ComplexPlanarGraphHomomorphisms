module

public import SymPlGH.Problem.TwoSorted.TwoSortedTaggedPublicRoot

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The explicit public graph of a tagged component

Erasing intrinsic shore records leaves the same planar incidence graph.
The connected typed promise supplies nonemptiness and connectivity for
the public rooted GH input; all three certificates are proof data.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation

noncomputable section

/-- The mixed codes that are connected typed graphs. -/
abbrev TaggedComponent :=
  {code : MixedCode // connectedTypedGraph code}

/-- A tagged component with its domain tags erased, as a one-label planar mixed code. -/
def TaggedComponent.erasedInput
    (code : TaggedComponent) :
    {g : MixedCode // g.PlanarValid 1 0} :=
  ⟨eraseDomains code.val,
    ⟨eraseDomains_valid code.val
        code.property.1.planarValid.1,
      by simpa only [eraseDomains_underlying] using
        code.property.1.planarValid.2⟩⟩

/-- The erased input of a tagged component has connected support. -/
theorem TaggedComponent.erasedInput_connected
    (code : TaggedComponent) :
    (PlanarHom.GraphComponentCode.support
      code.erasedInput.val).Connected := by
  simpa only [TaggedComponent.erasedInput,
    eraseDomains_support] using code.property.2.1

/-- The erased input of a tagged component has a vertex. -/
theorem TaggedComponent.erasedInput_nonempty
    (code : TaggedComponent) :
    0 < code.erasedInput.val.vertices := by
  exact code.property.2.2

/-- The exact connected nonempty public GH input represented by one
intrinsically shore-tagged mixed component. -/
def TaggedComponent.publicRootInput
    (code : TaggedComponent) :
    ConnectedNonemptyPlaneGraphInput := by
  let graph :=
    PlaneGraphInput.ofPlanarHomMixedInput
      code.erasedInput
  have hnonempty : 0 < graph.val.vertices := by
    exact code.erasedInput_nonempty
  have hconnected : ConnectedNonempty ⟨graph, hnonempty⟩ :=
    SymPlGH.GHStatement.ofPlanarHomMixedInput_connected
      code.erasedInput code.erasedInput_connected
  exact ⟨⟨graph, hnonempty⟩, hconnected⟩

end
end SymPlGH.TwoSorted
