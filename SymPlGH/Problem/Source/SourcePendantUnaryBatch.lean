module

public import PlanarHom.FixedPendantNetwork
public import PlanarHom.HomogeneousSourceOrientationMachines
public import PlanarHom.FisherExpansionMachines
public import SymPlGH.Problem.Source.SourceTypedGadgetBatch

/-!
# Costed pendant replacement for one mixed unary label

Each occurrence of the row-sum unary of a selected binary label is
replaced by one physical pendant edge. The construction retains the
old binary edges and declared vertices, including isolates.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.FixedGadgetNetwork

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped BigOperators Classical

/-- A one-port private leaf carrying a selected existing binary label. -/
def selectedPendantTemplate {b : ℕ} (selected : Fin b) : Template where
  boundary := 1
  privateCount := 1
  edges := [(0, 1, selected.val)]
  unaries := []

/-- Attaching the selected pendant template at a vertex is the rooted single pendant attachment. -/
theorem attachSelectedPendantTemplate_eq_rooted
    {b : ℕ} (selected : Fin b)
    (g : MixedCode) (v : ℕ) :
    attachTemplate (selectedPendantTemplate selected) g [v] =
      PlanarHom.RootedCodeMachines.attach
        PlanarHom.RootedGraph.singlePendant selected.val (v, g) := by
  simp [selectedPendantTemplate, attachTemplate,
    PlanarHom.RootedCodeMachines.attach,
    PlanarHom.RootedCodeMachines.newEdges,
    PlanarHom.RootedCodeMachines.endpoint,
    remapEdge, remapVertex,
    PlanarHom.RootedGraph.singlePendant]

/-- Erasing the domains of a plane valid code with one unary gives a plane valid code with no
    unaries. -/
theorem eraseDomains_planarValid {b : ℕ}
    (g : MixedCode) (hg : g.PlanarValid b 1) :
    (PlanarHom.HomogeneousSourceOrientation.eraseDomains g).PlanarValid b 0 := by
  constructor
  · constructor
    · exact hg.1.1
    · intro u hu
      simp [PlanarHom.HomogeneousSourceOrientation.eraseDomains] at hu
  · rw [PlanarHom.HomogeneousSourceOrientation.eraseDomains_underlying]
    exact hg.2

/-- The selected pendant template has a valid code. -/
theorem selectedPendantTemplate_valid
    {b : ℕ} (selected : Fin b) :
    (selectedPendantTemplate selected).code.Valid b 0 := by
  constructor
  · intro e he
    simp only [selectedPendantTemplate, Template.code,
      List.mem_singleton] at he
    subst e
    change 0 < 1 + 1 ∧ 1 < 1 + 1 ∧ selected.val < b
    exact ⟨by omega, by omega, selected.isLt⟩
  · intro u hu
    simp [selectedPendantTemplate, Template.code] at hu

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension b : ℕ}

end PlanarHom.FixedGadgetNetwork
