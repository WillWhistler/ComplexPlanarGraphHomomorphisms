module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRoot
public import SymPlGH.Source.Map.MapNumberedPermutations
public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoUpdate
public import SymPlGH.Source.Permutation.PermutationCheckerboardColourTransport

/-!
# Exact numbered read of a checkerboard degree-two contraction

The dense map is the twice-contracted permutation system numbered by
the ascending survivor row. The same row identifies the original flag
of every successor and of the protected root.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open SymPlGH.Algorithm.Pfaffian Equiv Equiv.Perm Permutation

variable {n : ℕ} {S : PermutationSystem (Fin n)} (M : S.DegreeTwoCut)

/-- Original dart numbers in dense output order. -/
def originalIndices : List ℕ := dartCrosswalk n (M.erased.map Fin.val)

/-- Dense addresses are ranks of the surviving original darts. -/
def number : M.Survivor ≃ Fin M.originalIndices.length :=
  (M.survivorEquiv.trans (Equiv.subtypeEquivRight fun d => by
    simp [List.mem_map,Fin.val_inj])).trans (dartCrosswalkNumber n (M.erased.map Fin.val))

/-- A survivor is numbered by the position of its origin among the original indices. -/
@[simp] theorem number_val (dart : M.Survivor) :
    (M.number dart).val = M.originalIndices.idxOf (M.origin dart).val := rfl

/-- The surviving dart at an index has the original index as origin. -/
@[simp] theorem number_symm_origin_val (i : Fin M.originalIndices.length) :
    (M.origin (M.number.symm i)).val = M.originalIndices.get i := rfl

/-- The actual contracted map in the same order as the writer. -/
def numberedAfter : MapCode := MapCode.ofNumberedPermutations M.number M.after.left M.after.right

/-- A degree-two update removes four darts. -/
theorem numberedAfter_dartCount_add_four : M.numberedAfter.dartCount + 4 = n := by
  have count := Fintype.card_congr M.number
  rw [Fintype.card_fin] at count
  have lost := M.card_survivor_add_four
  rw [Fintype.card_fin,count] at lost
  exact lost

/-- The numeric map after a degree-two update is well formed. -/
theorem numberedAfter_wellFormed : M.numberedAfter.WellFormed :=
  MapCode.ofNumberedPermutations_wellFormed M.number M.after.left M.after.right
    M.afterColouring.pairInvolutive M.afterColouring.pair_fixed_point_free

/-- The actual contraction and the new dense map have the same two
permutations under the printed dart numbering. -/
noncomputable def numberedAfterIso :
    M.after.Isomorphism (M.numberedAfter.componentPermutationSystem M.numberedAfter_wellFormed) where
  pointEquiv := M.number
  left_commutes d := by
    change M.number (M.after.left d) = M.number (M.after.left (M.number.symm (M.number d)))
    rw [M.number.symm_apply_apply]
  right_commutes d := by
    change M.number (M.after.right d) = M.number (M.after.right (M.number.symm (M.number d)))
    rw [M.number.symm_apply_apply]

/-- The checkerboard colouring of the numbered map after the degree-two move. -/
noncomputable def numberedAfterColouring :
    (M.numberedAfter.componentPermutationSystem M.numberedAfter_wellFormed).CheckerboardColouring :=
  M.afterColouring.transport M.numberedAfterIso

/-- Degree two contraction keeps the number of components. -/
theorem numberedAfter_componentCount : M.numberedAfter.componentCount = S.componentCount :=
  (M.numberedAfter.componentPermutationSystem_componentCount M.numberedAfter_wellFormed).symm.trans
    (M.numberedAfterIso.componentCount_eq.symm.trans M.componentCount_after)

/-- Degree two contraction of a planar system gives a planar map. -/
theorem numberedAfter_isPlanar (plane : S.planarEulerMeasure = 0) : M.numberedAfter.IsPlanar := by
  apply MapCode.ofNumberedPermutations_isPlanar M.number M.after.left M.after.right
    M.afterColouring.pairInvolutive M.afterColouring.pair_fixed_point_free
  have afterPlane := M.planarEulerMeasure_after.trans plane
  unfold planarEulerMeasure eulerPotential at afterPlane
  change (orbitCount M.after.left : ℤ) + orbitCount (M.after.left * M.after.right) -
    (Fintype.card M.Survivor / 2 : ℕ) = 2 * (M.after.componentCount : ℤ)
  omega

private theorem erased_read :
    numericDegreeTwoErased (numericSuccessorTable S.left,numericSuccessorTable S.right) M.dart.val =
      M.erased.map Fin.val := by
  simp only [numericDegreeTwoErased,numericSuccessorTable_getD]
  rfl

private theorem target_read (d : Fin n) :
    numericDegreeTwoTarget (numericSuccessorTable S.left) M.firstMate.val M.secondMate.val d.val =
      (M.spliceTarget d).val := by
  unfold numericDegreeTwoTarget spliceTarget
  simp only [Fin.val_inj,numericSuccessorTable_getD]
  by_cases first : d = M.firstMate
  · simp only [ite_eq_left first]
  · simp only [ite_eq_right first]
    by_cases second : d = M.secondMate
    · simp only [ite_eq_left second]
    · simp only [ite_eq_right second]

private theorem rotation_read :
    M.originalIndices.map (fun d => M.originalIndices.idxOf
      (numericDegreeTwoTarget (numericSuccessorTable S.left) M.firstMate.val M.secondMate.val
        ((numericSuccessorTable S.left)[d]?.getD 0))) =
      numericSuccessorTable M.numberedAfter.rotation := by
  apply rankedDartRow_eq M.originalIndices M.number (Fin.val ∘ M.origin)
    (fun i => (M.number_symm_origin_val i).symm) M.number_val M.after.left
  intro d
  change numericDegreeTwoTarget (numericSuccessorTable S.left) M.firstMate.val M.secondMate.val
    ((numericSuccessorTable S.left)[(M.origin d).val]?.getD 0) = (M.origin (M.after.left d)).val
  rw [numericSuccessorTable_getD,M.target_read,M.origin_after_left]

private theorem pairing_read :
    M.originalIndices.map (fun d => M.originalIndices.idxOf
      ((numericSuccessorTable S.right)[d]?.getD 0)) = numericSuccessorTable M.numberedAfter.pairing := by
  apply rankedDartRow_eq M.originalIndices M.number (Fin.val ∘ M.origin)
    (fun i => (M.number_symm_origin_val i).symm) M.number_val M.after.right
  intro d
  change (numericSuccessorTable S.right)[(M.origin d).val]?.getD 0 = (M.origin (M.after.right d)).val
  rw [numericSuccessorTable_getD,M.origin_after_right]

/-- The bit-costed update prints both genuine permutation rows, the
complete reverse crosswalk, and the root in the same dense numbering. -/
theorem numericDegreeTwoUpdate_correct :
    numericDegreeTwoUpdateProgram.run
        ((numericSuccessorTable S.left,numericSuccessorTable S.right),(M.dart.val,M.root.val)) =
      (M.originalIndices,((numericSuccessorTable M.numberedAfter.rotation,
        numericSuccessorTable M.numberedAfter.pairing),(M.number M.afterRoot).val)) := by
  rw [numericDegreeTwoUpdateProgram_run]
  simp only [numericDegreeTwoUpdate,numericSuccessorTable_getD,numericSuccessorTable_length,M.erased_read]
  refine Prod.ext rfl (Prod.ext (Prod.ext M.rotation_read M.pairing_read) ?_)
  change M.originalIndices.idxOf (numericDegreeTwoTarget (numericSuccessorTable S.left)
    M.firstMate.val M.secondMate.val M.root.val) = (M.number M.afterRoot).val
  rw [M.target_read,M.number_val,M.afterRoot_origin]

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
