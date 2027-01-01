module

public import PlanarHom.ColoredSeriesGadget
public import PlanarHom.EdgeSubstitutionReduction

/-!
# Ordered three-edge sandwiches for planar mixed queries

For source label `j`, the path uses the supplied interaction `T` at
both ends and `X j` in the middle. Its two private vertices have unit
weights. The finite roster preserves the original source label order.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarHom PlanarHom.TwoTerminal
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork

def sandwichPath : TwoTerminal (Fin 2) (Fin 3) :=
  threeEdgePath.reindexInternal finTwoEquiv.symm (Equiv.refl (Fin 3))

def sandwichLabels {n : ℕ} (j : Fin n) (edge : Fin 3) : Fin (n + 1) :=
  if edge.val = 1 then j.succ else 0

/-- The literal planar path for a source label, with numbered terminals
zero and one and private vertices two and three. -/
def twinSandwichTemplate {n : ℕ} (j : Fin n) : Template :=
  ofColoredTwoTerminal sandwichPath (sandwichLabels j)

/-- The sandwich template has two terminals. -/
@[simp] theorem twinSandwichTemplate_boundary {n : ℕ} (j : Fin n) :
    (twinSandwichTemplate j).boundary = 2 := rfl

/-- The sandwich template has two private vertices. -/
@[simp] theorem twinSandwichTemplate_privateCount {n : ℕ} (j : Fin n) :
    (twinSandwichTemplate j).privateCount = 2 := rfl

/-- The sandwich template has no unaries. -/
@[simp] theorem twinSandwichTemplate_unaries {n : ℕ} (j : Fin n) :
    (twinSandwichTemplate j).unaries = [] := rfl

/-- The list of the first `n` twin sandwich templates. -/
def twinSandwichTemplates (n : ℕ) : List Template :=
  List.ofFn (fun j : Fin n => twinSandwichTemplate j)

/-- There are `n` twin sandwich templates. -/
@[simp] theorem twinSandwichTemplates_length (n : ℕ) : (twinSandwichTemplates n).length = n :=
  List.length_ofFn

end SymPlGH.GHStatement
