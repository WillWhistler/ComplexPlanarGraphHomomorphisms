module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafCode

/-!
# Pairing of selected exceptional unary leaves

The explicit incidence code and the planar leaf schedule have the
same darts and pair each old or appended edge in the same way. The
cyclic rotation comparison is a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- Canonical map of the explicit selected-leaf incidence code. -/
noncomputable def caiFuMixedSelectedLeafTargetMap
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1) : MapCode :=
  let target := caiFuMixedSelectedLeafCode code base exceptionalLabel
  toMapCode target
    (canonicalRotation target htargetLeft htargetRight)

/-- Both maps have two darts per old or selected new edge. -/
theorem caiFuMixedSelectedLeafTargetMap_dartCount
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1) :
    (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
      htargetLeft htargetRight).dartCount =
    ((caiFuSelectedLeafSchedule base
      (caiFuMixedSelectedLeafSites code base exceptionalLabel)).build
      (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
      (caiFuCor76BaseMap base hleft hright)).dartCount := by
  rw [(caiFuSelectedLeafSchedule base
    (caiFuMixedSelectedLeafSites code base exceptionalLabel)).build_dartCount]
  change (base.edgeCount +
      (caiFuMixedSelectedLeafSites code base exceptionalLabel).length) * 2 =
    base.edgeCount * 2 +
      2 * (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
  omega

/-- Literal pairing-table equality with the selected planar surgery. -/
theorem caiFuMixedSelectedLeafTargetMap_pairingMatches
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1) :
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).2 =
    (markerMapNumericTables
      ((caiFuSelectedLeafSchedule base
        (caiFuMixedSelectedLeafSites code base exceptionalLabel)).build
        (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright))).2 := by
  let target := caiFuMixedSelectedLeafCode code base exceptionalLabel
  have htarget :
      (markerMapNumericTables
        (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
          htargetLeft htargetRight)).2 =
      edgeFlipTable target.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode target
      (canonicalRotation target htargetLeft htargetRight)
      htargetLeft
    have hflip := numericRawPairingTable_eq_edgeFlipTable
      target htargetLeft
    exact hpair.symm.trans hflip
  have hbase :
      (markerMapNumericTables
        (caiFuCor76BaseMap base hleft hright)).2 =
      edgeFlipTable base.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode base
      (canonicalRotation base hleft hright) hleft
    have hflip := numericRawPairingTable_eq_edgeFlipTable
      base hleft
    exact hpair.symm.trans hflip
  have hbuilt := markerLeafSchedule_pairing_eq_edgeFlipTable
    (caiFuSelectedLeafSchedule base
      (caiFuMixedSelectedLeafSites code base exceptionalLabel))
    (caiFuCor76BaseMap base hleft hright)
    (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
    (by simpa [caiFuCor76BaseMap] using hbase)
    (by simp [caiFuCor76BaseMap]; omega)
  rw [htarget]
  simpa [target, caiFuMixedSelectedLeafCode,
    caiFuCor76BaseMap] using hbuilt.symm

end SymPlGH.Bridge
