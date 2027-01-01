module

public import SymPlGH.Paper.Witnesses.FaceSurgeryPaths
public import SymPlGH.Paper.Witnesses.OrdinaryEulerValueQuery

/-!
# The pins in the order of the prescribed face

For a pinned plane input with an edge, the pinned vertices sorted by the first position at which
the walk around the prescribed face leaves them (`PinnedFaceInput.sortedPins`) are met at strictly
increasing positions of that walk. Starting the walk one dart earlier, the vertex where the
`i`-th dart arrives is the vertex the original walk leaves at step `i`, so the sorted pins are
the selected white-face ports of the face emitter (`facePick`, `facePorts`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing Function

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q)

/-- The dart before the prescribed one on its face. -/
def faceRoot : Dart (Fin input.graph.edges.length) := input.rotation.facePerm.symm input.face

theorem faceRoot_walk (n : ℕ) :
    ((input.rotation.rotation * reversePerm (Fin input.graph.edges.length))^[n + 1]) input.faceRoot
        =
      Star.walk input.rotation input.face n := by
  unfold Star.walk
  rw [Function.iterate_succ_apply]
  have h1 : (input.rotation.rotation * reversePerm (Fin input.graph.edges.length)) input.faceRoot =
      input.face :=
    input.rotation.facePerm.apply_symm_apply input.face
  rw [h1]
  change ((input.rotation.facePerm)^[n]) input.face = _
  rw [← Equiv.Perm.coe_pow]

theorem faceRoot_period :
    minimalPeriod (input.rotation.rotation * reversePerm (Fin input.graph.edges.length))
        input.faceRoot =
      Star.period input.rotation input.face := by
  unfold Star.period
  have h1 : (input.rotation.rotation * reversePerm (Fin input.graph.edges.length)) input.faceRoot =
      input.face :=
    input.rotation.facePerm.apply_symm_apply input.face
  change minimalPeriod input.rotation.facePerm input.faceRoot = _
  rw [← Function.minimalPeriod_apply (input.rotation.facePerm.injective.mem_periodicPts _)]
  exact congrArg _ h1

/-- The arrival vertex of the walk from `faceRoot` at step `i` is the vertex the walk from the
prescribed dart leaves at step `i`. -/
theorem visitVertex_faceRoot (i : Fin (minimalPeriod
    (input.rotation.rotation * reversePerm (Fin input.graph.edges.length))
    input.faceRoot)) :
    whiteFaceVisitVertex (R := input.rotation) input.faceRoot i =
      ((codeGraph input.graph input.valid).dartPair
          (Star.walk input.rotation input.face i.val)).1 := by
  unfold whiteFaceVisitVertex
  rw [← faceRoot_walk, Function.iterate_succ_apply']
  exact (input.rotation.rotation_host _).symm

/-- The positions of the sorted pins on the walk from `faceRoot`. -/
def facePick (j : Fin input.sortedPins.length) :
    Fin (minimalPeriod (input.rotation.rotation * reversePerm (Fin input.graph.edges.length))
        input.faceRoot) :=
  ⟨input.pinPos j, by rw [faceRoot_period]; exact input.pinPos_lt_period j j.isLt⟩

theorem facePick_strictMono : StrictMono input.facePick := fun _ j hij =>
  input.pinPos_strictMono hij j.isLt

theorem visitVertex_facePick (j : Fin input.sortedPins.length) :
    whiteFaceVisitVertex (R := input.rotation) input.faceRoot (input.facePick j) =
        input.pinAt j := by
  rw [visitVertex_faceRoot]
  exact (input.facePos_spec (input.pinAt_mem j.isLt)).2

theorem facePick_distinct :
    Injective (whiteFaceVisitVertex (R := input.rotation) input.faceRoot ∘ input.facePick) := by
  intro i j h
  simp only [Function.comp_apply, visitVertex_facePick] at h
  unfold pinAt at h
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff input.sortedPins_nodup).mp h)

/-- **The ports of the prescribed face**: the pinned vertices in the order of its walk. -/
def facePorts : Fin input.sortedPins.length ↪ Fin input.graph.vertices :=
  whiteFaceSelectedPorts (R := input.rotation) input.faceRoot input.facePick input.facePick_distinct

theorem facePorts_apply (j : Fin input.sortedPins.length) : input.facePorts j = input.pinAt j :=
  input.visitVertex_facePick j

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
