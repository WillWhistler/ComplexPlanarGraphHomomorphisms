module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryNamedResources
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafSchedule

/-!
# Physical repeated-leaf schedule for a fourth-root unary

Each source unary occurrence keeps its old edge and requests zero to
three additional pendant edges. The requests use actual old right-port
edge identifiers. Reusing an old variable dart is permitted: a later
leaf is attached at the same vertex, in a new local corner.

This file proves that the scheduled physical map is planar. Matching
its complete rotation table to an explicit encoded `RawCode` is the
remaining incidence-certificate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- Old edge identifiers at whose variable endpoints the new copies
must be attached. The source row and original right row are paired in
physical order. A malformed row contributes no site if it has no port. -/
def caiFuCor76OneUnaryLeafSites
    (code : RawInstance) (base : RawCode) :
    List (Fin base.edgeCount) :=
  (code.constraints.zip base.right).flatMap fun pair =>
    (pair.2.ports.take 1).flatMap fun edge =>
      List.replicate
        (caiFuCor76PowerCountOfLabel pair.1.label - 1) edge

/-- The source row determines each insertion site; the geometry always
uses the left dart of that old incidence edge. The bounds check makes
the schedule total on arbitrary intermediate maps. -/
def caiFuCor76OneUnaryLeafSchedule
    (code : RawInstance) (base : RawCode) :
    MapCode.MarkerLeafSchedule :=
  fun index map =>
    match (caiFuCor76OneUnaryLeafSites code base)[index]? with
    | none => none
    | some edge =>
        if h : 2 * edge.val < map.dartCount then
          some ⟨2 * edge.val, h⟩
        else none

/-- Every requested site remains a valid old left dart after all
earlier leaves have been added, even when the same site repeats. -/
theorem caiFuCor76OneUnaryLeafSchedule_step
    (code : RawInstance) (base : RawCode)
    (baseMap : MapCode)
    (hcount : baseMap.dartCount = base.edgeCount * 2)
    (index : Fin (caiFuCor76OneUnaryLeafSites code base).length) :
    (caiFuCor76OneUnaryLeafSchedule code base) index.val
        ((caiFuCor76OneUnaryLeafSchedule code base).build
          index.val baseMap) =
      some ⟨2 * (caiFuCor76OneUnaryLeafSites code base)[index.val].val,
        by
          have hbuilt :=
            (caiFuCor76OneUnaryLeafSchedule code base).build_dartCount
              index.val baseMap
          have hsite :=
            (caiFuCor76OneUnaryLeafSites code base)[index.val].isLt
          omega⟩ := by
  have hbound :
      2 * (caiFuCor76OneUnaryLeafSites code base)[index.val].val <
        ((caiFuCor76OneUnaryLeafSchedule code base).build
          index.val baseMap).dartCount := by
    have hbuilt :=
      (caiFuCor76OneUnaryLeafSchedule code base).build_dartCount
        index.val baseMap
    have hsite :=
      (caiFuCor76OneUnaryLeafSites code base)[index.val].isLt
    omega
  simp [caiFuCor76OneUnaryLeafSchedule, hbound]

/-- No requested step is an isolated marker. The control word is an
explicit list of attached old-dart indices, with repetitions allowed. -/
theorem caiFuCor76OneUnaryLeafSchedule_controls
    (code : RawInstance) (base : RawCode)
    (baseMap : MapCode)
    (hcount : baseMap.dartCount = base.edgeCount * 2) :
    markerLeafScheduleControls
        (caiFuCor76OneUnaryLeafSchedule code base) baseMap
        (caiFuCor76OneUnaryLeafSites code base).length =
      List.ofFn fun index : Fin
        (caiFuCor76OneUnaryLeafSites code base).length =>
          (true,
            2 * (caiFuCor76OneUnaryLeafSites code base)[index.val].val) := by
  rw [markerLeafScheduleControls_eq_ofFn]
  congr 1
  funext index
  rw [caiFuCor76OneUnaryLeafSchedule_step
    code base baseMap hcount index]

/-- The full repeated-leaf map is planar. This is the physical
planarity part of the source compiler, independent of signature tables. -/
theorem caiFuCor76OneUnaryLeafSchedule_builtIsPlanar
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    ((caiFuCor76OneUnaryLeafSchedule code base).build
      (caiFuCor76OneUnaryLeafSites code base).length
      (caiFuCor76BaseMap base hleft hright)).IsPlanar := by
  apply (caiFuCor76OneUnaryLeafSchedule code base).build_isPlanar
  exact (isPlane_iff_canonicalMapIsPlanar_of_incidence
    base hleft hright).mp hplane

end SymPlGH.Bridge
