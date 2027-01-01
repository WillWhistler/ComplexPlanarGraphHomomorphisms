module

public import SymPlGH.Literature.CompactOpeningSelectedOrbit

/-!
# The closed diagrams of a completed opening with a selected orbit, and their characters

The third clause of the lemma on the hidden structure, for the completion `N.Completed` of an
opening by a tensor-contractive C⋆ norm `N` with a selected orbit `S` (`CompletedOrbitSelection`),
which carries the finite group `A` of the classes of invertible labels:

* the closed diagrams, the endomorphisms of the unit, form a commutative algebra
  (`closedDiagram_comm`);
* its characters separate its elements (`closedDiagram_ext_of_characters`);
* the group `A` acts on these characters (`completedUnitAction`, through the transport of a closed
  diagram past an invertible label), and every orbit is finite (`closedDiagram_orbit_finite`);
* a closed diagram that is a number `z` before completion has the value `z` at every character
  (`closedDiagram_scalar_value`).

`closedDiagram_characters` collects the four facts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening SymPlGH.ComplexDagger WeakDual

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

local instance closedDiagramsMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance closedDiagramsPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance closedDiagramsLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
local instance closedDiagramsAlgebra : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

/-- **The closed diagrams commute.** -/
theorem closedDiagram_comm (u v : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) : u ≫ v = v ≫ u :=
  congrArg End.asHom (unitEnd_mul_comm (End.of v) (End.of u))

/-- **The characters separate the closed diagrams**: two closed diagrams with the same value at
every character are equal. -/
theorem closedDiagram_ext_of_characters (u v : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed)
    (h : ∀ x : completedUnitSpectrum N, x (End.of u) = x (End.of v)) : u = v := by
  apply (completedUnitSpectrumChart N).injective
  ext x
  exact h x

/-- **A number before completion is that number at every character.** -/
theorem closedDiagram_scalar_value (z : ℂ) (x : completedUnitSpectrum N) :
    x (End.of (N.toCompleted.map (z • 𝟙 (𝟙_ C)))) = z := by
  have h : completedUnitSpectrumChart N (N.toCompleted.map (z • 𝟙 (𝟙_ C))) x = z := by
    rw [N.toCompleted.map_smul, N.toCompleted.map_id]
    change completedUnitSpectrumChart N (z • 𝟙 (𝟙_ N.Completed)) x = z
    rw [(completedUnitSpectrumChart N).map_smul, completedUnitSpectrumChart_id]
    simp
  exact h

variable {A : Type w} [Group A] (S : CompletedOrbitSelection N A)

/-- **The orbits of the characters under the group of invertible labels are finite.** -/
theorem closedDiagram_orbit_finite (x : completedUnitSpectrum N) :
    letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso
    (MulAction.orbit A x).Finite := by
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  have := S.finiteLabels
  exact Set.finite_range _

/-- **The closed diagrams and their characters**: the closed diagrams of the completed opening form
a commutative algebra whose characters separate its elements; the group of invertible labels of the
selected orbit acts on the characters with finite orbits; and a closed diagram that is the number
`z` before completion has the value `z` at every character. -/
def ClosedDiagramCharacters : Prop :=
    (∀ u v : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed, u ≫ v = v ≫ u) ∧
    (∀ u v : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed,
      (∀ x : completedUnitSpectrum N, x (End.of u) = x (End.of v)) → u = v) ∧
    (letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso
     ∀ x : completedUnitSpectrum N, (MulAction.orbit A x).Finite) ∧
    (∀ (z : ℂ) (x : completedUnitSpectrum N), x (End.of (N.toCompleted.map (z • 𝟙 (𝟙_ C)))) = z)

/-- **The third clause of the lemma on the hidden structure** for every completed opening with a
selected orbit. -/
theorem closedDiagram_characters : ClosedDiagramCharacters N S :=
  ⟨closedDiagram_comm N, closedDiagram_ext_of_characters N, closedDiagram_orbit_finite N S,
    closedDiagram_scalar_value N⟩

end SymPlGH.Paper.OddMoment
