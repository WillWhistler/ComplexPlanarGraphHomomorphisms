module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleForests

/-!
# Inherited checkerboard colours after a numbered cut

Both bits are read from exactly the dart printed in the survivor
crosswalk. Bigon deletion dualizes twice, so its output uses the
same original shore and face bit conventions as the other cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian Equiv Equiv.Perm Permutation

variable {code : MapCode} {well : code.WellFormed}

/-- A local cut is terminal, or carries the inherited colours at
each of the printed retained dart addresses. -/
def CheckerboardCutColours
    (colour : (code.componentPermutationSystem well).CheckerboardColouring)
    (out : NumericDegreeTwoUpdate) : Prop :=
  ∃ next : MapCode, out.2.1 = next.checkerboardMoveRows ∧
    ((next.dartCount = 0 ∧ out.2.2 = 0) ∨
      ∃ (plane : next.IsPlane) (root : Fin next.dartCount)
        (nextColour : (next.componentPermutationSystem plane.1).CheckerboardColouring)
        (retained : Fin next.dartCount → Fin code.dartCount),
        root.val = out.2.2 ∧ out.1.length = next.dartCount ∧
        ∀ d, (retained d).val = out.1[d.val]?.getD 0 ∧
          nextColour.shore d = colour.shore (retained d) ∧
          nextColour.faceColour d = colour.faceColour (retained d))

/-- A live cut gives a surviving flag from the previous outside
face in the next outside orbit. Its address is read through the
same printed survivor crosswalk. -/
def CheckerboardCutRootFace (well : code.WellFormed) (oldRoot : Fin code.dartCount)
    (out : NumericDegreeTwoUpdate) : Prop :=
  ∃ next : MapCode, out.2.1 = next.checkerboardMoveRows ∧
    ((next.dartCount = 0 ∧ out.2.2 = 0) ∨
      ∃ (plane : next.IsPlane) (root : Fin next.dartCount)
        (_colour : (next.componentPermutationSystem plane.1).CheckerboardColouring)
        (retained : Fin next.dartCount → Fin code.dartCount),
        root.val = out.2.2 ∧ out.1.length = next.dartCount ∧
        (∀ d, (retained d).val = out.1[d.val]?.getD 0) ∧
        ∃ witness : Fin next.dartCount,
          (code.rotationPermutation well * code.pairingPermutation well).SameCycle oldRoot (retained witness) ∧
          (next.rotationPermutation plane.1 * next.pairingPermutation plane.1).SameCycle witness root)

private theorem cutReads_of_retained
    (colour : (code.componentPermutationSystem well).CheckerboardColouring)
    {next : MapCode} {nextWell : next.WellFormed} (row : List ℕ) (root : ℕ)
    (continuation : code.CheckerboardMoveOutput (row,(next.checkerboardMoveRows,root)))
    (nextColour : (next.componentPermutationSystem nextWell).CheckerboardColouring)
    (retained : Fin next.dartCount → Fin code.dartCount)
    (length : row.length = next.dartCount)
    (reads : ∀ d, (retained d).val = row[d.val]?.getD 0 ∧
      nextColour.shore d = colour.shore (retained d) ∧
      nextColour.faceColour d = colour.faceColour (retained d)) :
    ∀ (oldRoot : Fin code.dartCount),
      (∀ (plane : next.IsPlane) (nextRoot : Fin next.dartCount), nextRoot.val = root →
        ∃ witness : Fin next.dartCount,
          (code.rotationPermutation well * code.pairingPermutation well).SameCycle oldRoot (retained witness) ∧
          (next.rotationPermutation plane.1 * next.pairingPermutation plane.1).SameCycle witness nextRoot) →
      CheckerboardCutColours colour (row,(next.checkerboardMoveRows,root)) ∧
        CheckerboardCutRootFace well oldRoot (row,(next.checkerboardMoveRows,root)) := by
  intro oldRoot faceRead
  obtain ⟨other,_,_,rows,legal⟩ := continuation
  have same := checkerboardMoveRows_injective rows
  subst other
  rcases legal with done | ⟨plane,newRoot,rootRead,_⟩
  · exact ⟨⟨next,rfl,Or.inl done⟩,⟨next,rfl,Or.inl done⟩⟩
  · exact ⟨⟨next,rfl,Or.inr ⟨plane,newRoot,nextColour,retained,rootRead,length,reads⟩⟩,
      ⟨next,rfl,Or.inr ⟨plane,newRoot,nextColour,retained,rootRead,length,
        fun d => (reads d).1,faceRead plane newRoot rootRead⟩⟩⟩

private theorem read_row (row : List ℕ) (i : Fin row.length) : row.get i = row[i.val]?.getD 0 := by
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

variable (plane : code.IsPlane)
variable (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
variable {root dart : Fin code.dartCount}

abbrev NumericCheckerboardCutColours.S := code.componentPermutationSystem plane.1
open NumericCheckerboardCutColours

private theorem numericCheckerboardLocalCut_reads (kind : Fin 3)
    (move : (S plane).EligibleCheckerboardMove root dart kind) :
    let out := numericCheckerboardLocalCut code.checkerboardMoveRows root.val (kind,dart.val)
    CheckerboardCutColours colour out ∧ CheckerboardCutRootFace plane.1 root out := by
  have continued := code.numericCheckerboardLocalCut_continuation plane colour kind move
  fin_cases kind
  · let M : (S plane).DegreeTwoCut := ⟨root,dart,colour,move⟩
    have raw : numericDegreeTwoUpdateProgram.run (code.checkerboardMoveRows,(dart.val,root.val)) =
        (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) :=
      M.numericDegreeTwoUpdate_correct
    rw [numericDegreeTwoUpdateProgram_run] at raw
    have cut : numericCheckerboardLocalCut code.checkerboardMoveRows root.val (0,dart.val) =
        (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) := by
      simpa only [numericCheckerboardLocalCut,ite_eq_right (show (0 : Fin 3) ≠ 1 by decide)] using raw
    let out := numericCheckerboardLocalCut code.checkerboardMoveRows root.val (0,dart.val)
    change CheckerboardCutColours colour out ∧ CheckerboardCutRootFace plane.1 root out
    change code.CheckerboardMoveOutput (numericCheckerboardLocalCut code.checkerboardMoveRows root.val (0,dart.val))
      at continued
    unfold out
    rw [cut] at continued ⊢
    refine cutReads_of_retained colour _ _ continued M.numberedAfterColouring
      (M.origin ∘ M.number.symm) rfl
      (fun d => ⟨(M.number_symm_origin_val d).trans (read_row _ _),rfl,rfl⟩) root ?_
    intro _ newRoot rootRead
    have same : newRoot = M.number M.afterRoot := Fin.ext rootRead
    subst newRoot
    refine ⟨M.number M.afterRoot,?_,SameCycle.refl _ _⟩
    change (code.rotationPermutation plane.1 * code.pairingPermutation plane.1).SameCycle root (M.origin (M.number.symm (M.number M.afterRoot)))
    rw [M.number.symm_apply_apply]
    exact M.afterRoot_oldFace
  · let M := colour.bigonCut move
    have raw : numericBigonUpdateProgram.run (code.checkerboardMoveRows,(dart.val,root.val)) =
        (M.originalIndices,(M.numberedBigonAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) :=
      M.numericBigonUpdate_correct
    rw [numericBigonUpdateProgram_run,numericDegreeTwoUpdateProgram_run] at raw
    have cut : numericCheckerboardLocalCut code.checkerboardMoveRows root.val (1,dart.val) =
        (M.originalIndices,(M.numberedBigonAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) := by
      simpa only [numericCheckerboardLocalCut,ite_eq_left (rfl : (1 : Fin 3) = 1),ite_true] using raw
    let out := numericCheckerboardLocalCut code.checkerboardMoveRows root.val (1,dart.val)
    change CheckerboardCutColours colour out ∧ CheckerboardCutRootFace plane.1 root out
    change code.CheckerboardMoveOutput (numericCheckerboardLocalCut code.checkerboardMoveRows root.val (1,dart.val))
      at continued
    unfold out
    rw [cut] at continued ⊢
    refine cutReads_of_retained colour _ _ continued M.numberedBigonAfterColouring
      (M.origin ∘ M.number.symm) rfl
      (fun d => ⟨(M.number_symm_origin_val d).trans (read_row _ _),rfl,rfl⟩) root ?_
    intro _ newRoot rootRead
    have same : newRoot = M.number M.afterRoot := Fin.ext rootRead
    subst newRoot
    obtain ⟨mark,oldFace,currentFace⟩ := M.bigonAfter_rootFace
    refine ⟨M.number mark,?_,(sameCycle_congr M.number M.numberedBigonAfterIso.product_commutes _ _).mp currentFace⟩
    change (code.rotationPermutation plane.1 * code.pairingPermutation plane.1).SameCycle root (M.origin (M.number.symm (M.number mark)))
    rw [M.number.symm_apply_apply]
    exact oldFace
  · let M : (S plane).LeafCut := ⟨colour,root,dart,move⟩
    have planar := code.componentPermutationSystem_planarEulerMeasure_zero plane.1
      ((code.isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane)
    have connected : (S plane).componentCount = 1 :=
      (code.componentPermutationSystem_componentCount plane.1).trans
        (code.componentCount_eq_one_of_connected plane.2.2.1 plane.2.1)
    have raw : numericDegreeTwoUpdateProgram.run (code.checkerboardMoveRows,(dart.val,root.val)) =
        (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,
          if moved : M.afterDisk.left M.attachment ≠ M.attachment then
            (M.number (M.afterRoot moved)).val else 0)) :=
      M.numericLeafUpdate_correct planar connected
    rw [numericDegreeTwoUpdateProgram_run] at raw
    have cut : numericCheckerboardLocalCut code.checkerboardMoveRows root.val (2,dart.val) =
        (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,
          if moved : M.afterDisk.left M.attachment ≠ M.attachment then
            (M.number (M.afterRoot moved)).val else 0)) := by
      simpa only [numericCheckerboardLocalCut,ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)] using raw
    let out := numericCheckerboardLocalCut code.checkerboardMoveRows root.val (2,dart.val)
    change CheckerboardCutColours colour out ∧ CheckerboardCutRootFace plane.1 root out
    change code.CheckerboardMoveOutput (numericCheckerboardLocalCut code.checkerboardMoveRows root.val (2,dart.val))
      at continued
    unfold out
    rw [cut] at continued ⊢
    refine cutReads_of_retained colour _ _ continued M.numberedAfterColouring
      (M.origin ∘ M.number.symm) rfl
      (fun d => ⟨(M.number_symm_origin_val d).trans (read_row _ _),rfl,rfl⟩) root ?_
    intro live newRoot rootRead
    by_cases moved : M.afterDisk.left M.attachment ≠ M.attachment
    · rw [dite_eq_left moved] at rootRead
      have same : newRoot = M.number (M.afterRoot moved) := Fin.ext rootRead
      subst newRoot
      refine ⟨M.number (M.afterRoot moved),?_,SameCycle.refl _ _⟩
      change (code.rotationPermutation plane.1 * code.pairingPermutation plane.1).SameCycle root (M.origin (M.number.symm (M.number (M.afterRoot moved))))
      rw [M.number.symm_apply_apply]
      exact M.afterRoot_oldFace moved
    · let _ := (M.after_terminal_of_fixed planar connected (not_not.mp moved)).2
      have size := (Fintype.card_congr M.number).trans (Fintype.card_fin _)
      have empty : M.numberedAfter.dartCount = 0 := size.symm.trans Fintype.card_eq_zero
      exact (Nat.ne_of_gt live.2.1 empty).elim

/-- The actual numbered update reads the preserved shore and face
bits through the same survivor crosswalk as its pairing and rotation. -/
theorem numericCheckerboardLocalCut_colours (kind : Fin 3)
    (move : (S plane).EligibleCheckerboardMove root dart kind) :
    CheckerboardCutColours colour
      (numericCheckerboardLocalCut code.checkerboardMoveRows root.val (kind,dart.val)) :=
  (numericCheckerboardLocalCut_reads plane colour kind move).1

include colour in
/-- The selected cut transports the outside orbit through its
literal surviving flags. -/
theorem numericCheckerboardLocalCut_rootFace (kind : Fin 3)
    (move : (S plane).EligibleCheckerboardMove root dart kind) :
    CheckerboardCutRootFace plane.1 root
      (numericCheckerboardLocalCut code.checkerboardMoveRows root.val (kind,dart.val)) :=
  (numericCheckerboardLocalCut_reads plane colour kind move).2

end SymPlGH.Source.MapCode
