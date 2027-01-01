module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTemporaryNumericPrinter
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetRows
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetRightRows
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPalette

/-!
# Numeric correctness of the temporary Boolean copy target

The row printer uses the base incidence word, physically supplied
constraint and marker label indices, and a fixed left-palette offset.
The comparison here identifies its output with the induced temporary
query's raw code. Planarity follows from the separately supplied planar
base embedding and the proved marker map equality.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem ofFn_cast_eq {α : Type*} {m n : ℕ} (h : m = n)
    (f : Fin m → α) :
    List.ofFn (fun i : Fin n => f (Fin.cast h.symm i)) =
      List.ofFn f := by
  cases h
  rfl

private theorem numericRows_eq_of_projections
    (first second : List NumericRow)
    (hlabels : first.map Prod.fst = second.map Prod.fst)
    (hports : first.map Prod.snd = second.map Prod.snd) :
    first = second := by
  have hunzip : first.unzip = second.unzip := by
    simpa only [List.unzip_eq_map] using Prod.ext hlabels hports
  calc
    first = first.unzip.1.zip first.unzip.2 := (List.zip_unzip first).symm
    _ = second.unzip.1.zip second.unzip.2 := by rw [hunzip]
    _ = second := List.zip_unzip second

/-- The target's left port lists keep each old cyclic incidence row and
append its own marker edge. -/
theorem BooleanCSPIncidenceCodeOrder.physical_target_left_numeric_rows
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem
      (numbering.copyPortOrder problem) palette) :
    ((numbering.physicalTargetCode problem
      (numbering.copyPortOrder problem) palette resource).left.map
        fun row => row.ports.map Fin.val) =
      (numbering.rawCode problem).left.mapIdx
        (fun index row => row.ports.map Fin.val ++
          [Fintype.card (BooleanOccurrencePort problem) + index]) := by
  simp only [BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    BooleanCSPIncidenceCodeOrder.rawCode, List.map_ofFn,
    List.mapIdx_eq_ofFn, List.length_ofFn]
  congr 1
  funext row
  let v := numbering.variableIndex.symm row
  have harity : booleanLeftArity problem v =
      numbering.variableArity problem row + 1 := by
    simpa [BooleanCSPIncidenceCodeOrder.variableArity,
      booleanLeftArity, BooleanCopySlot, v] using
        (booleanCopyArity_eq_succ problem v)
  simp only [List.map_ofFn, Function.comp_apply]
  rw [← ofFn_cast_eq harity]
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, List.get_ofFn,
    List.map_ofFn, Fin.val_cast]
  congr 1
  · congr 1
    funext port
    have hport :
        Fin.cast harity.symm port.castSucc =
          (finCongr (booleanCopyArity_eq_succ problem v).symm)
            port.castSucc := by
      apply Fin.ext
      rfl
    rw [hport]
    have hwire := numbering.copyPortOrder_baseWire problem v port
    have hindex := congrArg (numbering.wireIndex problem) hwire
    rw [numbering.wireIndex_occurrence problem] at hindex
    change (numbering.wireIndex problem
      (booleanLeftWire problem (numbering.copyPortOrder problem) v
        ((finCongr (booleanCopyArity_eq_succ problem v).symm)
          port.castSucc))).val = _
    convert congrArg Fin.val hindex using 1
    · rfl
    · simp [Fin.cast, v]
  · have hwire := numbering.copyPortOrder_finalWire problem v
    have hindex := congrArg (numbering.wireIndex problem) hwire
    rw [numbering.wireIndex_marker problem] at hindex
    have hport :
        Fin.cast harity.symm (Fin.last (numbering.variableArity problem row)) =
          (finCongr (booleanCopyArity_eq_succ problem v).symm)
            (Fin.last (Fintype.card
              {port : BooleanOccurrencePort problem //
                port.variable problem = v})) := by
      apply Fin.ext
      rfl
    rw [hport]
    simp only [List.singleton_inj]
    change (numbering.wireIndex problem
      (booleanLeftWire problem (numbering.copyPortOrder problem) v
        ((finCongr (booleanCopyArity_eq_succ problem v).symm)
          (Fin.last (Fintype.card
            {port : BooleanOccurrencePort problem //
              port.variable problem = v}))))).val = _
    simpa only [Fin.val_natAdd, Equiv.apply_symm_apply, v]
      using congrArg Fin.val hindex

/-- The right-palette label indices occupy physical input frames in
constraint order, followed by the shared marker label. -/
def BooleanCSPFixedRightResource.physicalTemporaryLabels
    {K : Type} [Field K]
    (problem : WeightedInstance K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette K 2)
    (right : BooleanCSPFixedRightResource problem palette) :
    PhysicalTemporaryRightLabels :=
  (List.ofFn fun row : Fin (Fintype.card problem.Constraint) =>
      (right.constraintLabel (numbering.constraintIndex.symm row)).val,
    right.markerLabel.val)

/-- The source-paid numeric writer agrees with the exact temporary
target code when the physical label frames are the resource labels. -/
theorem numericTemporaryTargetProgram_induced
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette) :
    (numericTemporaryTargetProgram P.palette.left.length).run
        ((numbering.rawCode problem).toNumeric,
          right.physicalTemporaryLabels problem numbering P.palette) =
      (numbering.physicalTargetCode problem
        (numbering.copyPortOrder problem)
        (P.palette.extend
          (booleanDirectCopySignatures problem numbering) [])
        (right.direct problem numbering P.palette)).toNumeric := by
  rw [numericTemporaryTargetProgram_run]
  simp only [RawCode.toNumeric]
  apply Prod.ext
  · simp [BooleanCSPIncidenceCodeOrder.rawCode,
      BooleanCSPIncidenceCodeOrder.physicalTargetCode]
  apply Prod.ext
  · have hports := numbering.physical_target_left_numeric_rows problem
        (P.palette.extend
          (booleanDirectCopySignatures problem numbering) [])
        (right.direct problem numbering P.palette)
    apply numericRows_eq_of_projections
    · simp [Row.toNumeric, List.mapIdx_eq_ofFn,
        BooleanCSPIncidenceCodeOrder.rawCode,
        BooleanCSPIncidenceCodeOrder.physicalTargetCode,
        BooleanCSPFixedRightResource.direct,
        booleanTemporaryCopyLabel]
      funext row
      rfl
    · simpa [Row.toNumeric, List.mapIdx_eq_ofFn,
        List.map_ofFn, List.map_map, Function.comp_def,
        BooleanCSPIncidenceCodeOrder.rawCode] using hports.symm
  · have hports := numbering.physical_target_right_numeric_rows problem
        (numbering.copyPortOrder problem)
        (P.palette.extend
          (booleanDirectCopySignatures problem numbering) [])
        (right.direct problem numbering P.palette)
    apply numericRows_eq_of_projections
    · simp [Row.toNumeric, List.mapIdx_eq_ofFn,
        BooleanCSPIncidenceCodeOrder.rawCode,
        BooleanCSPIncidenceCodeOrder.physicalTargetCode,
        BooleanCSPFixedRightResource.direct,
        BooleanCSPFixedRightResource.physicalTemporaryLabels,
        BooleanCSPIncidenceCodeOrder.rightVertexIndex,
        BooleanCSPDirectPaletteResource.rightLabel,
        List.ofFn_add,
        finSumFinEquiv_symm_apply_natAdd]
      congr 1
      · congr 1
        funext row
        have hcast :
            (Fin.castLE (by omega : Fintype.card problem.Constraint ≤
                Fintype.card problem.Constraint + Fintype.card problem.Variable) row :
              Fin (Fintype.card problem.Constraint +
                Fintype.card problem.Variable)) =
              Fin.castAdd (Fintype.card problem.Variable) row := Fin.ext rfl
        simp [Row.toNumeric, hcast,
          finSumFinEquiv_symm_apply_castAdd]
    · simpa [Row.toNumeric, List.mapIdx_eq_ofFn,
        List.map_ofFn, List.map_map, Function.comp_def,
        BooleanCSPIncidenceCodeOrder.rawCode] using hports.symm

end SymPlGH.Bridge
