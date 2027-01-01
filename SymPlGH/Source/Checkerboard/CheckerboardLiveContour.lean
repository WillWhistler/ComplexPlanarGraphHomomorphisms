module

public import SymPlGH.Source.Checkerboard.CheckerboardForestContourPruning
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# The contours on the actual live checkerboard trees

Both occurrences of each forest edge survive in its live tree
exactly when needed by the marked original endpoints. The active
vertex and black host orders read the original contours on those
same kept edges, including the reversed face-centre convention.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {A B : Type*}

/-- Successor on the literal dart fibre of one cyclic component. -/
def orbitFibreRotation (p : Perm A) (component : OrbitQuotient p) :
    Perm {d // (⟦d⟧ : OrbitQuotient p) = component} :=
  p.subtypePerm (p := fun d => (⟦d⟧ : OrbitQuotient p) = component) (fun d => by
    rw [show (⟦p d⟧ : OrbitQuotient p) = ⟦d⟧ from
      Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl p d))])

/-- Restrict the marked successor to one of its cyclic components. -/
theorem FirstReturnOnEmbedding.on_orbit {p : Perm A} {q : Perm B} {origin : B → A}
    (read : FirstReturnOnEmbedding p q origin) (component : OrbitQuotient q) :
    FirstReturnOnEmbedding p (orbitFibreRotation q component) (origin ∘ Subtype.val) := by
  intro d
  obtain ⟨length,positive,finish,avoid⟩ := read d.val
  exact ⟨length,positive,finish,fun n pos early next => avoid n pos early next.val⟩

end SymPlGH.Source.Permutation

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)

abbrev CheckerboardLiveContour.p := source.rotationPermutation well
open CheckerboardLiveContour
abbrev CheckerboardLiveContour.q := current.rotationPermutation valid
abbrev CheckerboardLiveContour.oldFace := @p source well * source.pairingPermutation well
abbrev CheckerboardLiveContour.newFace := @q current valid * current.pairingPermutation valid

/-- The actual original edge names of the live vertex subtree. -/
abbrev checkerboardLiveVertexEdges (origin : Fin current.dartCount → Fin source.dartCount)
    (history : List NumericCheckerboardEdit) (v : OrbitQuotient (@q current valid)) : Set source.CanonicalEdgeDart :=
  namedSteinerEdges (source.checkerboardEdgeSource (@p source well)) (source.checkerboardEdgeTarget (@p source well))
    (source.checkerboardPrimalEdges history) (checkerboardLiveVertexTerminals (well := well) origin v)

/-- The actual original edge names of the live black host subtree. -/
abbrev checkerboardLiveFaceEdges (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (history : List NumericCheckerboardEdit) (f : OrbitQuotient (@newFace current valid)) :
    Set source.CanonicalEdgeDart :=
  namedSteinerEdges (source.checkerboardEdgeSource (@oldFace source well))
    (source.checkerboardEdgeTarget (@oldFace source well)) (source.checkerboardDualEdges history)
    (checkerboardLiveFaceTerminals (well := well) origin colour f)

include read in
/-- The printed rotation at a live vertex is the first return
through its actual trimmed tree, on the original marked half-edges. -/
theorem CheckerboardForestRead.liveVertex_firstReturn (v : OrbitQuotient (@q current valid)) :
    FirstReturnOnEmbedding
      (@p source well * checkerboardForestDartSwap well
        (checkerboardLiveVertexEdges (well := well) origin state.2 v))
      (orbitFibreRotation (@q current valid) v) (origin ∘ Subtype.val) := by
  have preserves (d : {d // (⟦d⟧ : OrbitQuotient (@q current valid)) = v}) :
      (⟦origin d.val⟧ : OrbitQuotient (@p source well)) ∈ checkerboardLiveVertexTerminals (well := well) origin v :=
    ⟨d.val,d.prop,rfl⟩
  let _ : Finite source.CanonicalEdgeDart := inferInstanceAs (Finite {d : Fin source.dartCount // d < source.pairing d})
  have covers := namedSteinerEdges_connect _ _ read.primal.forest (CheckerboardForestRead.vertexTerminals_connected origin read v)
  have prune := checkerboardForestFirstReturn_prune well (@p source well)
    (returned := orbitFibreRotation (@q current valid) v) (origin := origin ∘ Subtype.val)
    (read.contours.injective.comp Subtype.val_injective) read.primal.forest (namedSteinerEdges_subset _ _ _ _)
    (fun d e _ => covers _ (preserves d) _ (preserves e))
  exact prune.mp (read.contours.primal.on_orbit v)

end SymPlGH.Source.MapCode
