/-
Adapted from `planar-homomorphisms-lean/PlanarHom/ZeroOneBasicStructure.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.Structures

/-! Three zero-one component forms: a complete graph with loops, a complete
bipartite graph, and the one-vertex zero matrix. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace PlanarHom.ZeroOneBasicStructure
variable {C : Type}

def BasicZeroOneComponent (A : Matrix C C ℝ) : Prop :=
  (Nonempty C ∧ ∀i j,A i j=1) ∨
  (∃ side : C → Bool, Function.Surjective side ∧ ∀i j,A i j=if side i=side j then 0 else 1) ∨
  (Nonempty C ∧ Subsingleton C ∧ A=0)

end PlanarHom.ZeroOneBasicStructure
