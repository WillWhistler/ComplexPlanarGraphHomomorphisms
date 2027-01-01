module

public import SymPlGH.Problem.ParallelMeasuredOrientation
public import SymPlGH.Bridge.RotationContourGlobalEuler

/-!
# The exact parallel copy rows have zero planar Euler measure

The expanded rows keep the old connected components and add two
new digon faces per original edge. The proof uses the literal
parallel rotation and the incident vertices of the original graph.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization ParallelSource
open PlanarHom.FinitePermutationCycles SymPlGH.Bridge.RotationContour SymPlGH.Source.Permutation
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [Fintype V] [Fintype E] [DecidableEq (Dart E)] (R : RotationRows G)

omit [DecidableEq (Dart E)] in
private theorem no_isolates (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v) :
    Fintype.card {v : V // G.selectedDegree Finset.univ v = 0} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun v => ?_⟩
  obtain ⟨⟨e,b⟩,reads⟩ := incident v.val
  have empty := v.property
  rw [G.degree_eq_dartCard,Fintype.card_eq_zero_iff] at empty
  exact empty.false ⟨(e,!b),by cases b <;> exact reads⟩

private theorem original_euler (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v)
    (plane : (rotationSystem R).planarEulerMeasure = 0) :
    Fintype.card V + count (R.rotation*reversePerm E) =
      Fintype.card E + 2*G.componentCount Finset.univ := by
  have components := componentCount_eq_dartComponents_add_isolates R
  rw [no_isolates incident,add_zero] at components
  have vertexCount : orbitCount R.rotation = Fintype.card V :=
    (card_orbitQuotient R.rotation).symm.trans (Fisher.rotation_count_of_incident R incident)
  have faceCount : orbitCount (R.rotation * reversePerm E) = count (R.rotation*reversePerm E) :=
    (card_orbitQuotient _).symm
  have edgeCount : Fintype.card (Dart E) / 2 = Fintype.card E := by
    simp [Dart,Fintype.card_prod]
  change 2 * ((rotationSystem R).componentCount : ℤ) - (orbitCount R.rotation : ℤ) -
    (orbitCount (R.rotation * reversePerm E) : ℤ) + (Fintype.card (Dart E) / 2 : ℕ) = 0 at plane
  rw [← components,vertexCount,faceCount,edgeCount] at plane
  omega

/-- The planar Euler certificate transfers to the literal three
parallel arcs in each original directed row. -/
theorem parallelMeasured_eulerZero (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v)
    (plane : (rotationSystem R).planarEulerMeasure = 0) :
    (rotationSystem (ParallelSource.rows R 3)).planarEulerMeasure = 0 := by
  apply rotationMeasure_zero_of_globalEuler
  rw [no_isolates (parallel_incident 3 (by decide) incident),add_zero]
  exact parallel_euler R 3 (by decide) (original_euler R incident plane)

/-- The connected original rotation gives a forward measured drawing
of all three original parallel copies of each nonloop occurrence. -/
theorem exists_forwardParallel_of_plane (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v)
    (plane : (rotationSystem R).planarEulerMeasure = 0) (nonloop : ∀ e, G.src e ≠ G.dst e)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∃ M : MeasuredPlaneDrawing (ParallelSource.rows R 3), ∀ v, (M.row v).Forward := by
  obtain ⟨D⟩ := exists_measuredPlaneDrawing (ParallelSource.rows R 3) (parallelMeasured_eulerZero R incident plane)
  exact exists_forward_parallelMeasuredDrawing R D nonloop connected

end SymPlGH.Bridge.RotationWheel
