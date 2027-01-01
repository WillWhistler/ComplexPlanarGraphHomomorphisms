module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairSourceProjection
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure

/-!
# Source projections from the semantic complex quadratic phase

The field pairing needed by the local cyclic and pair projection
theorems can be taken to be the actual complex polarization of the
quadratic phase. The source word proves the current group is killed
by the fixed modulus, and the embedded primitive field root remains
primitive in `ℂ`. No separate field-valued pairing printer is needed
for local orthogonal splitting.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open scoped Classical Matrix

/-- A surjective word over `ZMod m` makes its target `m`-torsion,
even with arbitrarily redundant printed generators. -/
theorem sourceZModWord_killed
    {A : Type*} [AddCommGroup A]
    (m n : ℕ)
    (generatorMap : (Fin n → ZMod m) →+ A)
    (hsurj : Function.Surjective generatorMap) :
    ∀ x : A, m • x = 0 := by
  intro x
  obtain ⟨word, rfl⟩ := hsurj x
  rw [← map_nsmul]
  have hzero : m • word = 0 := by
    funext i
    simp
  rw [hzero, map_zero]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
