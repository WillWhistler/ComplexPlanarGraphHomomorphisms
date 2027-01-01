module

public import SymPlGH.Source.Checkerboard.CheckerboardLeafSplice
public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoCorrect

/-!
# The exact numeric leaf update

The same row splice implements the leaf move. On a retained row
only the first removed base corner can be a successor. The
numbered result keeps a dense-to-original crosswalk and uses
zero for the root when the dart set is exhausted.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.LeafCut

open SymPlGH.Algorithm.Pfaffian Equiv Equiv.Perm Permutation

variable {n : ℕ} {S : PermutationSystem (Fin n)} (M : S.LeafCut)

/-- The original indices of the darts surviving the leaf move. -/
def originalIndices : List ℕ := dartCrosswalk n (M.erased.map Fin.val)

/-- The numbering of the surviving darts by their original indices. -/
def number : M.Survivor ≃ Fin M.originalIndices.length :=
  (M.survivorEquiv.trans (Equiv.subtypeEquivRight fun d => by
    simp [List.mem_map, Fin.val_inj])).trans (dartCrosswalkNumber n (M.erased.map Fin.val))

/-- A survivor is numbered by the position of its origin among the original indices. -/
theorem number_val (dart : M.Survivor) :
    (M.number dart).val = M.originalIndices.idxOf (M.origin dart).val := rfl

/-- The surviving dart at an index has the original index as origin. -/
theorem number_symm_origin_val (i : Fin M.originalIndices.length) :
    (M.origin (M.number.symm i)).val = M.originalIndices.get i := rfl

/-- The numbered map code after the leaf move. -/
def numberedAfter : MapCode := MapCode.ofNumberedPermutations M.number M.after.left M.after.right

/-- A leaf update removes four darts. -/
theorem numberedAfter_dartCount_add_four : M.numberedAfter.dartCount + 4 = n := by
  have count := (Fintype.card_congr M.number).trans (Fintype.card_fin _)
  change M.originalIndices.length + 4 = n
  simpa only [← count, Fintype.card_fin] using M.card_survivor_add_four

/-- The numeric map after a leaf update is well formed. -/
theorem numberedAfter_wellFormed : M.numberedAfter.WellFormed :=
  MapCode.ofNumberedPermutations_wellFormed M.number M.after.left M.after.right
    M.afterColouring.pairInvolutive M.afterColouring.pair_fixed_point_free

noncomputable def numberedSystemIso {E : Type} {k : ℕ} (T : PermutationSystem E)
    (number : E ≃ Fin k)
    (well : (MapCode.ofNumberedPermutations number T.left T.right).WellFormed) :
    T.Isomorphism ((MapCode.ofNumberedPermutations number T.left T.right).componentPermutationSystem well) where
  pointEquiv := number
  left_commutes d := (MapCode.ofNumberedPermutations_rotation number T.left T.right d).symm
  right_commutes d := (MapCode.ofNumberedPermutations_pairing number T.left T.right d).symm

/-- The state after the leaf move is isomorphic to the system of its numbered map. -/
noncomputable def numberedAfterIso :
    M.after.Isomorphism (M.numberedAfter.componentPermutationSystem M.numberedAfter_wellFormed) :=
  numberedSystemIso M.after M.number M.numberedAfter_wellFormed

/-- The checkerboard colouring of the numbered map after the leaf move. -/
noncomputable def numberedAfterColouring :
    (M.numberedAfter.componentPermutationSystem M.numberedAfter_wellFormed).CheckerboardColouring :=
  M.afterColouring.transport M.numberedAfterIso

/-- A leaf cut of a planar system with moving attachment keeps the number of components. -/
theorem numberedAfter_componentCount (plane : S.planarEulerMeasure = 0)
    (moved : M.afterDisk.left M.attachment ≠ M.attachment) :
    M.numberedAfter.componentCount = S.componentCount :=
  (M.numberedAfter.componentPermutationSystem_componentCount M.numberedAfter_wellFormed).symm.trans
    (M.numberedAfterIso.componentCount_eq.symm.trans (M.after_plane_count_of_moved plane moved).2)

/-- A leaf cut of a connected planar system gives a planar map. -/
theorem numberedAfter_isPlanar (plane : S.planarEulerMeasure = 0) (connected : S.componentCount = 1) :
    M.numberedAfter.IsPlanar := by
  apply MapCode.ofNumberedPermutations_isPlanar M.number M.after.left M.after.right
    M.afterColouring.pairInvolutive M.afterColouring.pair_fixed_point_free
  have afterPlane : M.after.planarEulerMeasure = 0 := by
    by_cases fixed : M.afterDisk.left M.attachment = M.attachment
    · exact (M.after_terminal_of_fixed plane connected fixed).1
    · exact (M.after_plane_count_of_moved plane fixed).1
  unfold planarEulerMeasure eulerPotential at afterPlane
  change (orbitCount M.after.left : ℤ) + orbitCount (M.after.left * M.after.right) -
    (Fintype.card M.Survivor / 2 : ℕ) = 2 * (M.after.componentCount : ℤ)
  omega

private theorem erased_read :
    numericDegreeTwoErased (numericSuccessorTable S.left, numericSuccessorTable S.right) M.dart.val =
      M.erased.map Fin.val := by
  simp only [numericDegreeTwoErased, numericSuccessorTable_getD]
  rfl

private theorem target_read (d : Fin n) (avoid : d ≠ M.secondMate) :
    numericDegreeTwoTarget (numericSuccessorTable S.left) M.firstMate.val M.secondMate.val d.val =
      (M.spliceTarget d).val := by
  unfold numericDegreeTwoTarget spliceTarget
  simp only [Fin.val_inj, numericSuccessorTable_getD, ite_eq_right avoid]
  by_cases first : d = M.firstMate
  · simp only [ite_eq_left first]
  · simp only [ite_eq_right first]

private theorem rotation_read :
    M.originalIndices.map (fun d => M.originalIndices.idxOf
      (numericDegreeTwoTarget (numericSuccessorTable S.left) M.firstMate.val M.secondMate.val
        ((numericSuccessorTable S.left)[d]?.getD 0))) =
      numericSuccessorTable M.numberedAfter.rotation := by
  apply rankedDartRow_eq M.originalIndices M.number (Fin.val ∘ M.origin)
    (fun i => (M.number_symm_origin_val i).symm) M.number_val M.after.left
  intro d
  have avoid : S.left (M.origin d) ≠ M.secondMate := fun eq =>
    M.origin_ne_firstMate d (S.left.injective (eq.trans M.eligible.2.2.1.symm))
  change numericDegreeTwoTarget (numericSuccessorTable S.left) M.firstMate.val M.secondMate.val
    ((numericSuccessorTable S.left)[(M.origin d).val]?.getD 0) = (M.origin (M.after.left d)).val
  rw [numericSuccessorTable_getD, M.target_read _ avoid, M.origin_after_left]

private theorem pairing_read :
    M.originalIndices.map (fun d => M.originalIndices.idxOf
      ((numericSuccessorTable S.right)[d]?.getD 0)) = numericSuccessorTable M.numberedAfter.pairing := by
  apply rankedDartRow_eq M.originalIndices M.number (Fin.val ∘ M.origin)
    (fun i => (M.number_symm_origin_val i).symm) M.number_val M.after.right
  intro d
  change (numericSuccessorTable S.right)[(M.origin d).val]?.getD 0 = (M.origin (M.after.right d)).val
  rw [numericSuccessorTable_getD, M.origin_after_right]

/-- The leaf update emits the exact reduced map and the original
flag addresses. Its root continues on the same vertex and face
whenever the map has another edge. -/
theorem numericLeafUpdate_correct (plane : S.planarEulerMeasure = 0) (connected : S.componentCount = 1) :
    numericDegreeTwoUpdateProgram.run
        ((numericSuccessorTable S.left, numericSuccessorTable S.right), (M.dart.val, M.root.val)) =
      (M.originalIndices, ((numericSuccessorTable M.numberedAfter.rotation,
        numericSuccessorTable M.numberedAfter.pairing),
        if moved : M.afterDisk.left M.attachment ≠ M.attachment then (M.number (M.afterRoot moved)).val else 0)) := by
  rw [numericDegreeTwoUpdateProgram_run]
  simp only [numericDegreeTwoUpdate, numericSuccessorTable_getD, numericSuccessorTable_length, M.erased_read]
  refine Prod.ext rfl (Prod.ext (Prod.ext M.rotation_read M.pairing_read) ?_)
  change M.originalIndices.idxOf (numericDegreeTwoTarget (numericSuccessorTable S.left)
    M.firstMate.val M.secondMate.val M.root.val) = _
  by_cases moved : M.afterDisk.left M.attachment ≠ M.attachment
  · rw [dite_eq_left moved, M.target_read M.root M.root_ne_secondMate, M.number_val, M.afterRoot_origin]
  · rw [dite_eq_right moved]
    have empty := (M.after_terminal_of_fixed plane connected (not_not.mp moved)).2
    let _ := empty
    have size := (Fintype.card_congr M.number).trans (Fintype.card_fin _)
    have length : M.originalIndices.length = 0 := size.symm.trans Fintype.card_eq_zero
    rw [List.length_eq_zero_iff.mp length]
    rfl

end SymPlGH.Source.PermutationSystem.LeafCut
