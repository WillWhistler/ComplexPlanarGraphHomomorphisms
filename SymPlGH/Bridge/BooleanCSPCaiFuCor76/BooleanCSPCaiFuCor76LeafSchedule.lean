module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafCode
public import SymPlGH.Bridge.MarkerLeafNumericFold
public import SymPlGH.Bridge.MarkerLeafCanonicalPairing
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordPhysicalWriter
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram
public import SymPlGH.Complexity.TM2.NatShift

/-!
# The planar unary-leaf surgery schedule

At step `e` the Cai–Fu rewrite attaches one new unary edge after the
old left dart `2 * e`. The old site remains addressable because the
marker surgery appends its two new darts after all existing darts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2NatShift

/-- Attach one leaf at every old left incidence dart, in original
right-major edge order. The bounds test makes this a total schedule
on arbitrary intermediate maps. -/
def caiFuCor76LeafSchedule (base : RawCode) :
    MapCode.MarkerLeafSchedule :=
  fun index map =>
    if _hindex : index < base.edgeCount then
      if hsite : 2 * index < map.dartCount then
        some ⟨2 * index, hsite⟩
      else none
    else none

/-- The rotation map of a base code in which every edge has one port on each shore. -/
noncomputable def caiFuCor76BaseMap
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) : MapCode :=
  toMapCode base (canonicalRotation base hleft hright)

/-- The canonical map of the explicit enlarged ordered-port code. -/
noncomputable def caiFuCor76TargetMap
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) : MapCode :=
  let target := caiFuCor76LeafGeometryCode base
  toMapCode target
    (canonicalRotation target
      (caiFuCor76LeafCode_leftIncidence base (fun _ => 0) hleft)
      (caiFuCor76LeafCode_rightIncidence base (fun _ => 0) hright))

/-- Every attachment site is a genuine old left dart in the map
present at its step. The same old site is never reused. -/
theorem caiFuCor76LeafSchedule_step
    (base : RawCode) (baseMap : MapCode)
    (hcount : baseMap.dartCount = base.edgeCount * 2)
    (edge : Fin base.edgeCount) :
    (caiFuCor76LeafSchedule base) edge.val
      ((caiFuCor76LeafSchedule base).build edge.val baseMap) =
        some ⟨2 * edge.val, by
          have hbuilt :=
            (caiFuCor76LeafSchedule base).build_dartCount
              edge.val baseMap
          omega⟩ := by
  have hbound : 2 * edge.val <
      ((caiFuCor76LeafSchedule base).build edge.val baseMap).dartCount := by
    have hbuilt :=
      (caiFuCor76LeafSchedule base).build_dartCount
        edge.val baseMap
    omega
  simp [caiFuCor76LeafSchedule, edge.isLt, hbound]

/-- The source control word contains exactly one attached control per
old occurrence, at the physical left dart for that occurrence. -/
theorem caiFuCor76LeafSchedule_controls
    (base : RawCode) (baseMap : MapCode)
    (hcount : baseMap.dartCount = base.edgeCount * 2) :
    markerLeafScheduleControls (caiFuCor76LeafSchedule base)
        baseMap base.edgeCount =
      List.ofFn fun edge : Fin base.edgeCount =>
        (true, 2 * edge.val) := by
  rw [markerLeafScheduleControls_eq_ofFn]
  congr 1
  funext edge
  rw [caiFuCor76LeafSchedule_step base baseMap hcount edge]

/-- The concrete sequence of all `E` pendant insertions is planar
for every certified plane base incidence code. -/
theorem caiFuCor76LeafSchedule_builtIsPlanar
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    ((caiFuCor76LeafSchedule base).build base.edgeCount
      (caiFuCor76BaseMap base hleft hright)).IsPlanar := by
  apply (caiFuCor76LeafSchedule base).build_isPlanar
  exact (isPlane_iff_canonicalMapIsPlanar_of_incidence
    base hleft hright).mp hplane

/-- Both the explicit enlarged code and the scheduled map have exactly
`4E` physical darts, with unchanged names for all old darts. -/
theorem caiFuCor76LeafSchedule_dartCount
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    (caiFuCor76TargetMap base hleft hright).dartCount =
      ((caiFuCor76LeafSchedule base).build base.edgeCount
        (caiFuCor76BaseMap base hleft hright)).dartCount := by
  rw [(caiFuCor76LeafSchedule base).build_dartCount]
  change (base.edgeCount + base.edgeCount) * 2 =
    base.edgeCount * 2 + 2 * base.edgeCount
  omega

/-- The actual explicit code and the actual planar surgery have the
same complete edge-flip pairing table. -/
theorem caiFuCor76LeafSchedule_pairingMatches
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).2 =
    (markerMapNumericTables
      ((caiFuCor76LeafSchedule base).build base.edgeCount
        (caiFuCor76BaseMap base hleft hright))).2 := by
  let target := caiFuCor76LeafGeometryCode base
  let targetLeft := caiFuCor76LeafCode_leftIncidence
    base (fun _ => 0) hleft
  let targetRight := caiFuCor76LeafCode_rightIncidence
    base (fun _ => 0) hright
  have htarget :
      (markerMapNumericTables
        (caiFuCor76TargetMap base hleft hright)).2 =
      edgeFlipTable target.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode target
      (canonicalRotation target targetLeft targetRight) targetLeft
    have hflip := numericRawPairingTable_eq_edgeFlipTable target
      targetLeft
    exact hpair.symm.trans hflip
  have hbase :
      (markerMapNumericTables
        (caiFuCor76BaseMap base hleft hright)).2 =
      edgeFlipTable base.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode base
      (canonicalRotation base hleft hright) hleft
    have hflip := numericRawPairingTable_eq_edgeFlipTable base hleft
    exact hpair.symm.trans hflip
  have hbuilt := markerLeafSchedule_pairing_eq_edgeFlipTable
    (caiFuCor76LeafSchedule base)
    (caiFuCor76BaseMap base hleft hright) base.edgeCount
    (by simpa [caiFuCor76BaseMap] using hbase)
    (by simp [caiFuCor76BaseMap]; omega)
  rw [htarget]
  simpa [target, caiFuCor76LeafGeometryCode,
    caiFuCor76LeafCode, caiFuCor76BaseMap] using hbuilt.symm

abbrev N_booleanCSPCaiFuCor76LeafSchedule := natBitEncoding
abbrev LN_booleanCSPCaiFuCor76LeafSchedule := listBitEncoding N_booleanCSPCaiFuCor76LeafSchedule
abbrev BooleanCSPCaiFuCor76LeafSchedule.Control := prodBitEncoding boolBitEncoding N_booleanCSPCaiFuCor76LeafSchedule
open BooleanCSPCaiFuCor76LeafSchedule
abbrev BooleanCSPCaiFuCor76LeafSchedule.Raw := RawInstance.complexityBitEncoding
abbrev Source_booleanCSPCaiFuCor76LeafSchedule := prodBitEncoding Raw rawCodeBitEncoding
abbrev BooleanCSPCaiFuCor76LeafSchedule.Tables := prodBitEncoding LN_booleanCSPCaiFuCor76LeafSchedule LN_booleanCSPCaiFuCor76LeafSchedule

/-- Read the original ordered occurrence word and print one literal
attachment control for each occurrence edge. -/
noncomputable def caiFuCor76LeafControlsProgram :
    Program RawInstance (List (Bool × ℕ))
      Raw (listBitEncoding Control) :=
  (mapFramedList
    ((constant N_booleanCSPCaiFuCor76LeafSchedule boolBitEncoding true).fanout doubleProgram)).comp
      rawInstanceOccurrenceIDsProgram

/-- The leaf controls program lists the controls `(true, 2 * edge)` for each scope entry. -/
@[simp] theorem caiFuCor76LeafControlsProgram_run
    (code : RawInstance) :
    caiFuCor76LeafControlsProgram.run code =
      (List.range code.scopeEntryCount).map fun edge =>
        (true, 2 * edge) := by
  simp [caiFuCor76LeafControlsProgram,
    rawInstanceOccurrenceIDsProgram_run,
    doubleProgram]

/-- This source-paid standard-TM2 machine computes the complete map
tables after one unary leaf per old occurrence edge. Its input is the
physical numeric CSP and encoded incidence code. -/
noncomputable def caiFuCor76LeafMapTablesProgram :
    Program (RawInstance × RawCode) (List ℕ × List ℕ)
      Source_booleanCSPCaiFuCor76LeafSchedule Tables := by
  let code : Program _ RawInstance Source_booleanCSPCaiFuCor76LeafSchedule Raw :=
    projectFirst Raw rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuCor76LeafSchedule rawCodeBitEncoding :=
    projectSecond Raw rawCodeBitEncoding
  let tables := numericRawMapTablesProgram.comp
    (Gaussian.rawCodeToNumericProgram.comp base)
  let controls := caiFuCor76LeafControlsProgram.comp code
  exact markerLeafNumericSourceProgram.comp
    (tables.fanout controls)

/-- The leaf map tables program computes the leaf tables from the rotation and pairing tables of
    the base code. -/
@[simp] theorem caiFuCor76LeafMapTablesProgram_run
    (code : RawInstance) (base : RawCode) :
    caiFuCor76LeafMapTablesProgram.run (code, base) =
      markerLeafNumericSourceProgram.run
        ((numericRawRotationTable base.toNumeric,
            numericRawPairingTable base.toNumeric),
          (List.range code.scopeEntryCount).map fun edge =>
            (true, 2 * edge)) := by
  simp [caiFuCor76LeafMapTablesProgram,
    caiFuCor76LeafControlsProgram_run,
    numericRawMapTablesProgram_run]

end SymPlGH.Bridge
