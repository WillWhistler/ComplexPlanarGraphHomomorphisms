module

public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoCorrect
public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The numbered bigon writer by duality

The face-table writer provides the dual rotation on the
same darts. Apply the degree-two program there, then read the face
row of the contracted dual to return to the primal. The crosswalk
and the contracted root keep their printed names in both views.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NumericCheckerboardBigonUpdate.NatWord := natBitEncoding
open NumericCheckerboardBigonUpdate
abbrev NumericCheckerboardBigonUpdate.Row := listBitEncoding NatWord
abbrev NumericCheckerboardBigonUpdate.Map := numericCheckerboardMapBits

/-- The numeric dual replaces only the rotation by its face row. -/
noncomputable def numericCheckerboardDualProgram : Program NumericCheckerboardMap NumericCheckerboardMap Map Map :=
  numericMapFaceTableProgram.fanout (projectSecond Row Row)

/-- The dual program replaces the rotation table by the face table. -/
@[simp] theorem numericCheckerboardDualProgram_run (map : NumericCheckerboardMap) :
    numericCheckerboardDualProgram.run map = (numericMapFaceTable map,map.2) := by
  simp only [numericCheckerboardDualProgram,Program.fanout_run,numericMapFaceTableProgram_run,projectSecond_run]

noncomputable def dualDegreeTwoOutput :
    Program NumericDegreeTwoUpdate NumericDegreeTwoUpdate numericDegreeTwoUpdateBits numericDegreeTwoUpdateBits := by
  let rootedMap := projectSecond Row (prodBitEncoding Map NatWord)
  let origins := projectFirst Row (prodBitEncoding Map NatWord)
  let map := (projectFirst Map NatWord).comp rootedMap
  let root := (projectSecond Map NatWord).comp rootedMap
  exact origins.fanout ((numericCheckerboardDualProgram.comp map).fanout root)

private theorem dualDegreeTwoOutput_run (out : NumericDegreeTwoUpdate) :
    dualDegreeTwoOutput.run out = (out.1,((numericMapFaceTable out.2.1,out.2.1.2),out.2.2)) := by
  simp only [dualDegreeTwoOutput,Program.fanout_run,Program.comp_run,
    projectFirst_run,projectSecond_run,numericCheckerboardDualProgram_run]

/-- Delete a selected bounded bigon using the degree-two writer in
the dual and the same dense dart crosswalk. -/
noncomputable def numericBigonUpdateProgram :
    Program (NumericCheckerboardMap × (ℕ × ℕ)) NumericDegreeTwoUpdate
      numericDegreeTwoUpdateInputBits numericDegreeTwoUpdateBits :=
  dualDegreeTwoOutput.comp (numericDegreeTwoUpdateProgram.comp
    (numericCheckerboardDualProgram.parallel (Program.identity (prodBitEncoding NatWord NatWord))))

/-- The bigon update program removes a bigon at the dart from the numeric map. -/
@[simp] theorem numericBigonUpdateProgram_run (map : NumericCheckerboardMap) (dart root : ℕ) :
    numericBigonUpdateProgram.run (map,(dart,root)) =
      let out := numericDegreeTwoUpdateProgram.run ((numericMapFaceTable map,map.2),(dart,root))
      (out.1,((numericMapFaceTable out.2.1,out.2.1.2),out.2.2)) := by
  simp only [numericBigonUpdateProgram,Program.comp_run,Program.parallel_run,Program.identity_run,
    numericCheckerboardDualProgram_run,dualDegreeTwoOutput_run]

namespace MapCode

/-- Exchange the vertex and face tables on the same numbered darts. -/
def checkerboardDual (code : MapCode) : MapCode := ⟨code.dartCount,code.faceRotation,code.pairing⟩

/-- The checkerboard dual is well formed. -/
theorem checkerboardDual_wellFormed (code : MapCode) (well : code.WellFormed) :
    code.checkerboardDual.WellFormed :=
  ⟨(code.facePermutation well).bijective,well.2⟩

noncomputable def checkerboardDualIso (code : MapCode) (well : code.WellFormed) :
    (code.componentPermutationSystem well).faceDual.Isomorphism
      (code.checkerboardDual.componentPermutationSystem (code.checkerboardDual_wellFormed well)) where
  pointEquiv := Equiv.refl _
  left_commutes _ := rfl
  right_commutes _ := rfl

/-- A simultaneous numbering also numbers the dual, with the same
point equivalence. -/
noncomputable def checkerboardDualNumbering {D : Type*} {S : PermutationSystem D}
    (code : MapCode) (well : code.WellFormed) (I : S.Isomorphism (code.componentPermutationSystem well)) :
    S.faceDual.Isomorphism
      (code.checkerboardDual.componentPermutationSystem (code.checkerboardDual_wellFormed well)) where
  pointEquiv := I.pointEquiv
  left_commutes d := (I.product_commutes d).trans ((code.checkerboardDualIso well).left_commutes (I.pointEquiv d))
  right_commutes d := (I.right_commutes d).trans ((code.checkerboardDualIso well).right_commutes (I.pointEquiv d))

end MapCode

namespace PermutationSystem.DegreeTwoCut

open Equiv Equiv.Perm Permutation

variable {n : ℕ} {S : PermutationSystem (Fin n)} (M : S.faceDual.DegreeTwoCut)

/-- The reindexed primal map after deleting the selected bigon. -/
def numberedBigonAfter : MapCode := M.numberedAfter.checkerboardDual

/-- The numeric map after a bigon update is well formed. -/
theorem numberedBigonAfter_wellFormed : M.numberedBigonAfter.WellFormed :=
  M.numberedAfter.checkerboardDual_wellFormed M.numberedAfter_wellFormed

/-- Deleting a bigon removes four darts. -/
theorem numberedBigonAfter_dartCount_add_four : M.numberedBigonAfter.dartCount + 4 = n := by
  change M.numberedAfter.dartCount + 4 = n
  exact M.numberedAfter_dartCount_add_four

/-- The bigon state after the move is isomorphic to the system of its numbered map, through the
    dual numbering. -/
noncomputable def numberedBigonAfterIso :
    M.bigonAfter.Isomorphism (M.numberedBigonAfter.componentPermutationSystem M.numberedBigonAfter_wellFormed) :=
  M.numberedAfter.checkerboardDualNumbering M.numberedAfter_wellFormed M.numberedAfterIso

/-- The checkerboard colouring of the numbered map after the bigon move. -/
noncomputable def numberedBigonAfterColouring :
    (M.numberedBigonAfter.componentPermutationSystem M.numberedBigonAfter_wellFormed).CheckerboardColouring :=
  M.afterColouring.faceDual.transport M.numberedBigonAfterIso

/-- Deleting a bigon keeps the number of components. -/
theorem numberedBigonAfter_componentCount : M.numberedBigonAfter.componentCount = S.componentCount :=
  (M.numberedBigonAfter.componentPermutationSystem_componentCount M.numberedBigonAfter_wellFormed).symm.trans
    (M.numberedBigonAfterIso.componentCount_eq.symm.trans M.bigonAfter_componentCount)

/-- Deleting a bigon from a planar system gives a planar map. -/
theorem numberedBigonAfter_isPlanar (plane : S.planarEulerMeasure = 0) : M.numberedBigonAfter.IsPlanar := by
  apply (M.numberedBigonAfter.isPlanar_iff_componentEulerMeasure_eq_zero M.numberedBigonAfter_wellFormed).mpr
  rw [← M.numberedBigonAfter.componentPermutationSystem_planarEulerMeasure M.numberedBigonAfter_wellFormed,
    ← M.numberedBigonAfterIso.planarEulerMeasure_eq,M.bigonAfter_planarEulerMeasure,plane]

/-- The costed bigon update writes exactly the two primal deletion
rows, their original dart crosswalk, and the same continued root. -/
theorem numericBigonUpdate_correct :
    numericBigonUpdateProgram.run
        ((numericSuccessorTable S.left,numericSuccessorTable S.right),(M.dart.val,M.root.val)) =
      (M.originalIndices,((numericSuccessorTable M.numberedBigonAfter.rotation,
        numericSuccessorTable M.numberedBigonAfter.pairing),(M.number M.afterRoot).val)) := by
  simp only [numericBigonUpdateProgram_run]
  have dualRow : numericMapFaceTable (numericSuccessorTable S.left,numericSuccessorTable S.right) =
      numericSuccessorTable S.faceDual.left :=
    numericMapFaceTable_mapCode ⟨n,S.left,S.right⟩
  have update := M.numericDegreeTwoUpdate_correct
  rw [show S.faceDual.right = S.right from rfl] at update
  rw [dualRow,update]
  simp only [numericMapFaceTable_mapCode]
  rfl

end PermutationSystem.DegreeTwoCut
end SymPlGH.Source
