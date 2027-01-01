module

public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect

/-!
# Dense numeric face equations

The costed solver uses one row for each dart number. The face ID of a
genuine orbit is its least dart; unused dart numbers get a zero
boundary vector and hence a zero phase target. This module packages
the full dense table in the numeric incidence interface.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open scoped Classical

abbrev NumericFace_planeNumericDenseFaceData (code : RawCode) :=
  Fin (code.edgeCount * 2)

/-- The two numbered face endpoints of a physical edge in a fixed raw
rotation. -/
noncomputable def rawNumericFaceSource (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (edge : Fin code.edgeCount) : NumericFace_planeNumericDenseFaceData code :=
  rawFaceNumericId code rotation
    (⟦(edge, false)⟧)

/-- The numeric face on the target side of an edge. -/
noncomputable def rawNumericFaceTarget (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (edge : Fin code.edgeCount) : NumericFace_planeNumericDenseFaceData code :=
  rawFaceNumericId code rotation
    (⟦(edge, true)⟧)

/-- The Boolean incidence test agrees with the elementary cut of
the dense numeric face domain, including unused face IDs. -/
theorem numericIncidenceBit_denseUnitCut
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (face : NumericFace_planeNumericDenseFaceData code)
    (edge : Fin code.edgeCount) :
    numericIncidenceBit face.val
        ((rawNumericFaceSource code rotation edge).val,
         (rawNumericFaceTarget code rotation edge).val) =
      binaryOdd
        (unitFaceCut
          (rawNumericFaceSource code rotation)
          (rawNumericFaceTarget code rotation)
          face edge) := by
  have hsval :
      (rawNumericFaceSource code rotation edge).val = face.val ↔
        rawNumericFaceSource code rotation edge = face := by
    exact Fin.ext_iff.symm
  have htval :
      (rawNumericFaceTarget code rotation edge).val = face.val ↔
        rawNumericFaceTarget code rotation edge = face := by
    exact Fin.ext_iff.symm
  by_cases hs : rawNumericFaceSource code rotation edge = face <;>
    by_cases ht : rawNumericFaceTarget code rotation edge = face <;>
    simp only [numericIncidenceBit, unitFaceCut_apply,
      hsval, htval, hs, ht,
      decide_true, decide_false, ite_eq_left,
      Bool.true_xor, Bool.false_xor] <;>
    decide

/-- The dense numeric phase target has the exact Koszul meaning at
every printed row, whether or not the ID names a genuine face. -/
theorem numericRawFacePhaseTarget_denseUnitCut
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation)
    (face : NumericFace_planeNumericDenseFaceData code) :
    boolFlipBit
      (numericRawFacePhaseTarget
        (numericRawFaceEndpointPairs code.toNumeric)
        (numericRawOrderedDarts code.toNumeric) face.val) =
      koszulBinaryPhase code
        (unitFaceCut
          (rawNumericFaceSource code rotation)
          (rawNumericFaceTarget code rotation) face) := by
  apply numericRawFacePhaseTarget_eq_koszul
  intro edge
  have hpairs := rawCodeFaceEndpointPairs_mapFaces
    code rotation hleft
      (numericRawMapTables_eq_toMapCode
        code rotation hleft hright hrotation)
  rw [rawCodeFaceEndpointPairsProgram_run] at hpairs
  rw [hpairs]
  simpa [List.getElem?_ofFn, edge.isLt,
    rawNumericFaceSource, rawNumericFaceTarget,
    rawFaceNumericId_mk] using
    numericIncidenceBit_denseUnitCut
      code rotation face edge

/-- The dense costed numeric tables satisfy the exact equations used
by the incidence solver. The face type is all dart numbers;
unused numbers are harmless zero-boundary rows. -/
noncomputable def rawDenseFaceMaskNumericData
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation) :
    FaceMaskNumericData (NumericFace_planeNumericDenseFaceData code) code := by
  have hrotationTable := numericRawRotationTable_eq_toMapCode
    code rotation hleft hright hrotation
  have hlength :
      (numericRawRotationTable code.toNumeric).length =
        code.edgeCount * 2 := by
    have h := congrArg List.length hrotationTable
    simpa [toMapCode] using h
  have htargetsLength :
      (rawCodeFacePhaseTargetsProgram.run code).length =
        code.edgeCount * 2 := by
    rw [rawCodeFacePhaseTargetsProgram_run]
    simp [numericRawFacePhaseTargets, hlength]
  refine {
    faceCount := code.edgeCount * 2
    faceIndex := Equiv.refl _
    source := rawNumericFaceSource code rotation
    target := rawNumericFaceTarget code rotation
    targets := rawCodeFacePhaseTargetsProgram.run code
    targets_length := htargetsLength
    edges := rawCodeFaceEndpointPairsProgram.run code
    edges_eq := ?_
    target_phase := ?_
  }
  · simpa [rawNumericFaceSource,
      rawNumericFaceTarget, rawFaceNumericId_mk,
      Function.id_def] using
      rawCodeFaceEndpointPairs_mapFaces
        code rotation hleft
        (numericRawMapTables_eq_toMapCode
          code rotation hleft hright hrotation)
  · intro face
    change boolFlipBit
      ((rawCodeFacePhaseTargetsProgram.run code)[face.val]) =
      koszulBinaryPhase code
        (unitFaceCut (rawNumericFaceSource code rotation)
          (rawNumericFaceTarget code rotation) face)
    have hentry :
        (rawCodeFacePhaseTargetsProgram.run code)[face.val] =
          numericRawFacePhaseTarget
            (numericRawFaceEndpointPairs code.toNumeric)
            (numericRawOrderedDarts code.toNumeric)
            face.val := by
      simp [rawCodeFacePhaseTargetsProgram_run,
        numericRawFacePhaseTargets,
        List.getElem_mapIdx]
    rw [hentry]
    exact numericRawFacePhaseTarget_denseUnitCut
      code rotation hleft hright hrotation face

/-- Enlarging a finite face-label set along an injection does not
change the edge-cut range: potentials on used labels extend by zero. -/
theorem endpointCutMap_range_injectiveRelabel
    {e : ℕ} {Face Dense : Type*}
    [Fintype Face] [DecidableEq Face]
    [Fintype Dense] [DecidableEq Dense]
    (embed : Face → Dense)
    (hinjective : Function.Injective embed)
    (source target : Fin e → Face) :
    LinearMap.range
      (endpointCutMap (embed ∘ source)
        (embed ∘ target)) =
    LinearMap.range
      (endpointCutMap source target) := by
  apply Submodule.ext
  intro bits
  constructor
  · rintro ⟨potential, hpotential⟩
    refine ⟨potential ∘ embed, ?_⟩
    funext edge
    have h := congrFun hpotential edge
    simpa [endpointCutMap_apply,
      Function.comp_def] using h
  · rintro ⟨potential, hpotential⟩
    let extension : Dense → ZMod 2 :=
      fun value =>
        if h : ∃ face, embed face = value then
          potential (Classical.choose h)
        else 0
    have hext (face : Face) :
        extension (embed face) = potential face := by
      have h : ∃ other, embed other = embed face :=
        ⟨face, rfl⟩
      have hchosen : Classical.choose h = face :=
        hinjective (Classical.choose_spec h)
      simp [extension, h, hchosen]
    refine ⟨extension, ?_⟩
    funext edge
    have h := congrFun hpotential edge
    simpa [endpointCutMap_apply,
      Function.comp_def, hext] using h

/-- On a componentwise planar raw rotation, the dense numeric face
cuts span exactly the allowed even edge flows. -/
theorem rawDenseFaceCutRange_eq_evenEdgeFlows_of_flagEuler
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation)
    (hEuler :
      Fintype.card (OrbitQuotient
          (rawFlagSystem code rotation).left) +
        Fintype.card (FaceOrbit
          (rawFlagSystem code rotation)) =
        code.edgeCount +
          2 * Fintype.card
            (rawFlagSystem code rotation).ComponentQuotient) :
    LinearMap.range
      (endpointCutMap (rawNumericFaceSource code rotation)
        (rawNumericFaceTarget code rotation)) =
      evenEdgeFlows code := by
  have hlabel := endpointCutMap_range_injectiveRelabel
    (rawFaceNumericId code rotation)
    (rawFaceNumericId_injective code rotation)
    (rawFaceSource code rotation)
    (rawFaceTarget code rotation)
  have hraw := rawFaceCutRange_eq_evenEdgeFlows_of_flagEuler
    code rotation hEuler
    (evenEdgeFlows_eq_vertexCycleKernel
      code hleft hright rotation hrotation)
  exact hlabel.trans hraw

/-- The mask returned by the standard polynomial-time numeric solver
represents the exact Koszul phase on every allowed even edge flow. -/
theorem exists_rawDenseFaceSolver_phaseMask_of_isPlane
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    ∃ rotation : Equiv.Perm (Dart code),
      ∃ hrotation : RotationMatches code rotation,
        ∃ toggles : List Bool,
          solveNumericIncidenceParityProgram.run
              ((rawDenseFaceMaskNumericData
                  code rotation hleft hright hrotation).targets,
               (rawDenseFaceMaskNumericData
                  code rotation hleft hright hrotation).edges) =
              some toggles ∧
          ∀ bits ∈ evenEdgeFlows code,
            koszulBinaryPhase code bits =
              edgeMaskPhase
                ((rawDenseFaceMaskNumericData
                    code rotation hleft hright hrotation).edgeMask toggles)
                bits := by
  obtain ⟨rotation, hrotation, hEuler⟩ :=
    exists_rawFlagSystem_componentEuler_of_isPlane
      code hleft hright hplane
  let data := rawDenseFaceMaskNumericData
    code rotation hleft hright hrotation
  have hrange :
      LinearMap.range
        (endpointCutMap data.source data.target) =
      evenEdgeFlows code := by
    change LinearMap.range
      (endpointCutMap (rawNumericFaceSource code rotation)
        (rawNumericFaceTarget code rotation)) =
      evenEdgeFlows code
    exact rawDenseFaceCutRange_eq_evenEdgeFlows_of_flagEuler
      code rotation hleft hright hrotation hEuler
  have hadd := koszulAdditive_of_isPlane
    code hleft hright hplane
  obtain ⟨toggles, hresult⟩ :=
    data.solver_returns_some hrange hadd
  refine ⟨rotation, hrotation, toggles, hresult, ?_⟩
  exact data.solver_some_phase_on_even
    hrange hadd toggles hresult

end SymPlGH.Bridge
