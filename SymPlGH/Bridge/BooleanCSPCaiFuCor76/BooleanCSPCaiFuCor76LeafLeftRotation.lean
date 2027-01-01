module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafRightRotation
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort

/-!
# Left-dart rotation under the Cai–Fu unary-leaf schedule

Each ordered variable row doubles every original port into an old
occurrence followed by its new unary leaf. The first two generic
lemmas identify the physical even and odd positions of these pairs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem pairFlat_getEven
    {α β : Type} (first second : α → β)
    (xs : List α) (index : ℕ) :
    (xs.flatMap fun value => [first value, second value])[2 * index]? =
      (xs[index]?).map first := by
  induction xs generalizing index with
  | nil => simp
  | cons value tail ih =>
      cases index with
      | zero => rfl
      | succ index =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp)]
          simp only [List.length_cons, List.length_nil]
          have hindex : 2 * (index + 1) - 2 = 2 * index := by omega
          rw [hindex, ih]
          rfl

private theorem pairFlat_getOdd
    {α β : Type} (first second : α → β)
    (xs : List α) (index : ℕ) :
    (xs.flatMap fun value => [first value, second value])[
      2 * index + 1]? = (xs[index]?).map second := by
  induction xs generalizing index with
  | nil => simp
  | cons value tail ih =>
      cases index with
      | zero => rfl
      | succ index =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by
            simp only [List.length_cons, List.length_nil]
            omega)]
          simp only [List.length_cons, List.length_nil]
          have hindex : 2 * (index + 1) + 1 - 2 =
              2 * index + 1 := by omega
          rw [hindex, ih]
          rfl

/-- The even position of each doubled row is the unchanged old edge. -/
theorem caiFuCor76LeafLeftRow_getOld
    (base : RawCode) (row : Row base.edgeCount)
    (port : Fin row.ports.length) :
    (caiFuCor76LeafLeftRow base row).ports.get
        ⟨2 * port.val, by
          rw [caiFuCor76LeafLeftRow_ports_length]
          omega⟩ =
      caiFuCor76OldEdge base (row.ports.get port) := by
  have hget := pairFlat_getEven
    (caiFuCor76OldEdge base)
    (caiFuCor76LeafEdge base) row.ports port.val
  have hlt : 2 * port.val <
      (caiFuCor76LeafLeftRow base row).ports.length := by
    rw [caiFuCor76LeafLeftRow_ports_length]
    omega
  change (caiFuCor76LeafLeftRow base row).ports[2 * port.val]? =
    (row.ports[port.val]?).map (caiFuCor76OldEdge base) at hget
  rw [List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem port.isLt] at hget
  simpa only [Option.map_some, Option.some.injEq,
    List.get_eq_getElem] using hget

/-- The odd position of each doubled row is that occurrence's unary
leaf edge. -/
theorem caiFuCor76LeafLeftRow_getLeaf
    (base : RawCode) (row : Row base.edgeCount)
    (port : Fin row.ports.length) :
    (caiFuCor76LeafLeftRow base row).ports.get
        ⟨2 * port.val + 1, by
          rw [caiFuCor76LeafLeftRow_ports_length]
          omega⟩ =
      caiFuCor76LeafEdge base (row.ports.get port) := by
  have hget := pairFlat_getOdd
    (caiFuCor76OldEdge base)
    (caiFuCor76LeafEdge base) row.ports port.val
  have hlt : 2 * port.val + 1 <
      (caiFuCor76LeafLeftRow base row).ports.length := by
    rw [caiFuCor76LeafLeftRow_ports_length]
    omega
  change (caiFuCor76LeafLeftRow base row).ports[
      2 * port.val + 1]? =
    (row.ports[port.val]?).map (caiFuCor76LeafEdge base) at hget
  rw [List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem port.isLt] at hget
  simpa only [Option.map_some, Option.some.injEq,
    List.get_eq_getElem] using hget

/-- Reading one target left row is exactly the doubled source row
at the same variable index. -/
theorem caiFuCor76LeafCode_leftRow
    (base : RawCode) (label : Fin base.edgeCount → ℕ)
    (row : Fin base.left.length) :
    (caiFuCor76LeafCode base label).left.get
        ⟨row.val, by
          rw [caiFuCor76LeafCode_left_length]
          exact row.isLt⟩ =
      caiFuCor76LeafLeftRow base (base.left.get row) := by
  change (base.left.map (caiFuCor76LeafLeftRow base))[row.val] =
    caiFuCor76LeafLeftRow base base.left[row.val]
  rw [List.getElem_map]

/-- At an original left port, the enlarged cyclic row rotates first
to that occurrence's unary leaf. -/
theorem caiFuCor76LeafLeftRow_nextOld
    (base : RawCode) (row : Row base.edgeCount)
    (port : Fin row.ports.length) :
    (caiFuCor76LeafLeftRow base row).nextPort
        ⟨2 * port.val, by
          rw [caiFuCor76LeafLeftRow_ports_length]
          omega⟩ =
      caiFuCor76LeafEdge base (row.ports.get port) := by
  let expanded := caiFuCor76LeafLeftRow base row
  have hlt : 2 * port.val + 1 < expanded.ports.length := by
    rw [caiFuCor76LeafLeftRow_ports_length]
    omega
  have hget := pairFlat_getOdd
    (caiFuCor76OldEdge base)
    (caiFuCor76LeafEdge base) row.ports port.val
  change expanded.ports[2 * port.val + 1]? =
    (row.ports[port.val]?).map (caiFuCor76LeafEdge base) at hget
  rw [List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem port.isLt] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  change expanded.ports[(2 * port.val + 1) % expanded.ports.length]'
      (Nat.mod_lt _ (by omega)) =
    caiFuCor76LeafEdge base row.ports[port.val]
  simpa only [Nat.mod_eq_of_lt hlt] using hget

/-- After the unary leaf, the enlarged row rotates to the next old
occurrence in the source variable's cyclic order. -/
theorem caiFuCor76LeafLeftRow_nextLeaf
    (base : RawCode) (row : Row base.edgeCount)
    (port : Fin row.ports.length) :
    (caiFuCor76LeafLeftRow base row).nextPort
        ⟨2 * port.val + 1, by
          rw [caiFuCor76LeafLeftRow_ports_length]
          omega⟩ =
      caiFuCor76OldEdge base (row.nextPort port) := by
  let expanded := caiFuCor76LeafLeftRow base row
  have hpositive : 0 < row.ports.length :=
    Nat.zero_lt_of_lt port.isLt
  let next : Fin row.ports.length :=
    ⟨(port.val + 1) % row.ports.length,
      Nat.mod_lt _ hpositive⟩
  have hlt : 2 * next.val < expanded.ports.length := by
    rw [caiFuCor76LeafLeftRow_ports_length]
    omega
  have hget := pairFlat_getEven
    (caiFuCor76OldEdge base)
    (caiFuCor76LeafEdge base) row.ports next.val
  change expanded.ports[2 * next.val]? =
    (row.ports[next.val]?).map (caiFuCor76OldEdge base) at hget
  rw [List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem next.isLt] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  have hindex :
      (2 * port.val + 1 + 1) % expanded.ports.length =
        2 * next.val := by
    rw [caiFuCor76LeafLeftRow_ports_length]
    change (2 * (port.val + 1)) %
      (2 * row.ports.length) =
        2 * ((port.val + 1) % row.ports.length)
    exact Nat.mul_mod_mul_left 2 (port.val + 1)
      row.ports.length
  change expanded.ports[(2 * port.val + 1 + 1) %
      expanded.ports.length]'(Nat.mod_lt _ (by omega)) =
    caiFuCor76OldEdge base
      (row.ports.get next)
  simpa only [hindex, next, List.get_eq_getElem] using hget

private theorem cai_fu_cor76_controls_pairwise (base : RawCode) :
    (List.ofFn fun edge : Fin base.edgeCount =>
      (true, 2 * edge.val)).Pairwise
        (fun first second =>
          first.1 = false ∨ second.1 = false ∨
            first.2 ≠ second.2) := by
  apply List.pairwise_ofFn.mpr
  intro first second hlt
  right
  right
  change 2 * first.val ≠ 2 * second.val
  have hval : first.val < second.val := hlt
  omega

private theorem caiFuCor76ControlsAvoid_before
    (base : RawCode) (edge : Fin base.edgeCount) :
    MarkerControlsAvoid
      ((List.ofFn fun old : Fin base.edgeCount =>
        (true, 2 * old.val)).take edge.val)
      (2 * edge.val) := by
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  let selected : Fin controls.length :=
    ⟨edge.val, by simp [controls, edge.isLt]⟩
  have hselected : (controls.get selected).1 = true := by
    simp [controls, selected]
  have h := markerControlsAvoid_take controls
    (cai_fu_cor76_controls_pairwise base) selected hselected
  simpa [controls, selected] using h

private theorem caiFuCor76ControlsAvoid_after
    (base : RawCode) (edge : Fin base.edgeCount) :
    MarkerControlsAvoid
      ((List.ofFn fun old : Fin base.edgeCount =>
        (true, 2 * old.val)).drop (edge.val + 1))
      (2 * edge.val) := by
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  let selected : Fin controls.length :=
    ⟨edge.val, by simp [controls, edge.isLt]⟩
  have hselected : (controls.get selected).1 = true := by
    simp [controls, selected]
  have h := markerControlsAvoid_drop_succ controls
    (cai_fu_cor76_controls_pairwise base) selected hselected
  simpa [controls, selected] using h

private theorem caiFuCor76Controls_split
    (base : RawCode) (edge : Fin base.edgeCount) :
    (List.ofFn fun old : Fin base.edgeCount =>
      (true, 2 * old.val)) =
    (List.ofFn fun old : Fin base.edgeCount =>
      (true, 2 * old.val)).take edge.val ++
      (true, 2 * edge.val) ::
      (List.ofFn fun old : Fin base.edgeCount =>
        (true, 2 * old.val)).drop (edge.val + 1) := by
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  let selected : Fin controls.length :=
    ⟨edge.val, by simp [controls, edge.isLt]⟩
  have hselected : controls.get selected = (true, 2 * edge.val) := by
    simp [controls, selected]
  have hfront := List.take_append_getElem selected.isLt
  have hwhole := List.take_append_drop (edge.val + 1) controls
  change controls.take edge.val ++ [controls.get selected] =
    controls.take (edge.val + 1) at hfront
  rw [← hfront] at hwhole
  simpa [controls, hselected, List.append_assoc] using hwhole.symm

/-- The `e`th old left dart points to the new near dart created at
step `e` of the planar surgery. -/
theorem caiFuCor76LeafSchedule_oldLeft
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      ((caiFuCor76LeafSchedule base).build base.edgeCount
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val]? =
      some (2 * (base.edgeCount + edge.val)) := by
  let tables := markerMapNumericTables
    (caiFuCor76BaseMap base hleft hright)
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  have hsite : 2 * edge.val < tables.1.length := by
    simp [tables, markerMapNumericTables, caiFuCor76BaseMap]
    omega
  have hfold := markerLeafNumericFold_selectedLast tables
    (controls.take edge.val) (controls.drop (edge.val + 1))
    (2 * edge.val) hsite (caiFuCor76ControlsAvoid_after base edge)
  have hsplit := caiFuCor76Controls_split base edge
  change controls = _ at hsplit
  rw [← hsplit] at hfold
  rw [cai_fu_cor76_fold_tables base hleft hright hplane] at hfold
  have htake : (controls.take edge.val).length = edge.val := by
    simp [controls]
  rw [htake] at hfold
  change _ = some (tables.1.length + 2 * edge.val) at hfold
  have hbaseLength : tables.1.length = 2 * base.edgeCount := by
    simp [tables, markerMapNumericTables, caiFuCor76BaseMap]
    omega
  rw [hbaseLength] at hfold
  simpa only [Nat.mul_add] using hfold

private theorem row_nextPort_cast {n : ℕ} {first second : Row n}
    (h : first = second) (port : Fin second.ports.length) :
    first.nextPort
        (Fin.cast (congrArg (fun current => current.ports.length) h).symm
          port) = second.nextPort port := by
  cases h
  rfl

/-- The explicit target map sends an old left occurrence to its
new unary leaf, at the particular source row and port. -/
theorem caiFuCor76LeafTarget_oldLeft_atPort
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (row : Fin base.left.length)
    (port : Fin (base.left.get row).ports.length) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * ((base.left.get row).ports.get port).val]? =
      some (2 * (base.edgeCount +
        ((base.left.get row).ports.get port).val)) := by
  let target := caiFuCor76LeafGeometryCode base
  let targetLeft := caiFuCor76LeafCode_leftIncidence
    base (fun _ => 0) hleft
  let targetRight := caiFuCor76LeafCode_rightIncidence
    base (fun _ => 0) hright
  let targetRow : Fin target.left.length :=
    ⟨row.val, by
      change row.val < (caiFuCor76LeafCode base (fun _ => 0)).left.length
      simpa only [caiFuCor76LeafCode_left_length] using row.isLt⟩
  have hrow : target.left.get targetRow =
      caiFuCor76LeafLeftRow base (base.left.get row) :=
    caiFuCor76LeafCode_leftRow base (fun _ => 0) row
  let sourcePort : Fin
      (caiFuCor76LeafLeftRow base (base.left.get row)).ports.length :=
    ⟨2 * port.val, by rw [caiFuCor76LeafLeftRow_ports_length]; omega⟩
  let targetPort : Fin (target.left.get targetRow).ports.length :=
    Fin.cast (congrArg (fun current => current.ports.length) hrow).symm
      sourcePort
  have htarget := markerMapNumericTables_toMapCode_left_port
    target (canonicalRotation target targetLeft targetRight)
    (canonicalRotation_matches target targetLeft targetRight)
    targetRow targetPort
  have hcurrent : (target.left.get targetRow).ports.get targetPort =
      caiFuCor76OldEdge base ((base.left.get row).ports.get port) := by
    simpa [target, targetRow, targetPort, sourcePort,
      caiFuCor76LeafGeometryCode, caiFuCor76LeafCode, Fin.cast] using
      caiFuCor76LeafLeftRow_getOld base (base.left.get row) port
  have hnext : (target.left.get targetRow).nextPort targetPort =
      caiFuCor76LeafEdge base ((base.left.get row).ports.get port) := by
    exact (row_nextPort_cast hrow sourcePort).trans
      (caiFuCor76LeafLeftRow_nextOld base (base.left.get row) port)
  rw [hcurrent, hnext] at htarget
  change (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[_]? = _ at htarget
  simpa [caiFuCor76OldEdge, caiFuCor76LeafEdge,
    Nat.add_comm] using htarget

/-- The old left half of the target rotation table agrees with
the planar unary-leaf schedule at every source edge. -/
theorem caiFuCor76LeafLeftRotation_old
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * edge.val]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * edge.val]? := by
  let position := (sidePortEquiv base.left hleft).symm edge
  have hedge : (base.left.get position.1).ports.get position.2 = edge := by
    change (sidePortEquiv base.left hleft) position = edge
    exact Equiv.apply_symm_apply _ edge
  have htarget := caiFuCor76LeafTarget_oldLeft_atPort
    base hleft hright position.1 position.2
  rw [hedge] at htarget
  exact htarget.trans
    (caiFuCor76LeafSchedule_oldLeft
      base hleft hright hplane edge).symm

private theorem caiFuCor76ControlsAvoid_newNear
    (base : RawCode) (edge : Fin base.edgeCount) :
    MarkerControlsAvoid
      ((List.ofFn fun old : Fin base.edgeCount =>
        (true, 2 * old.val)).drop (edge.val + 1))
      (2 * base.edgeCount + 2 * edge.val) := by
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  intro control hmem
  have hwhole : control ∈ controls := by
    change control ∈ List.ofFn fun old : Fin base.edgeCount =>
      (true, 2 * old.val)
    rw [caiFuCor76Controls_split base edge]
    simp only [List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hmem)
  obtain ⟨other, rfl⟩ := List.mem_ofFn.mp hwhole
  right
  change 2 * other.val ≠ 2 * base.edgeCount + 2 * edge.val
  have := other.isLt
  omega

/-- A newly attached near dart carries the old left successor of
the source occurrence after all leaf attachments have finished. -/
theorem caiFuCor76LeafSchedule_newLeft
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      ((caiFuCor76LeafSchedule base).build base.edgeCount
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * (base.edgeCount + edge.val)]? =
      (markerMapNumericTables
        (caiFuCor76BaseMap base hleft hright)).1[
          2 * edge.val]? := by
  let tables := markerMapNumericTables
    (caiFuCor76BaseMap base hleft hright)
  let controls := List.ofFn fun old : Fin base.edgeCount =>
    (true, 2 * old.val)
  have hsite : 2 * edge.val < tables.1.length := by
    simp [tables, markerMapNumericTables, caiFuCor76BaseMap]
    omega
  have htake : (controls.take edge.val).length = edge.val := by
    simp [controls]
  have hbaseLength : tables.1.length = 2 * base.edgeCount := by
    simp [tables, markerMapNumericTables, caiFuCor76BaseMap]
    omega
  have hfold := markerLeafNumericFold_newNear_attached tables
    (controls.take edge.val) (controls.drop (edge.val + 1))
    (2 * edge.val) hsite (caiFuCor76ControlsAvoid_before base edge)
    (by
      have h := caiFuCor76ControlsAvoid_newNear base edge
      simpa [hbaseLength, htake, controls, Nat.mul_comm] using h)
  have hsplit := caiFuCor76Controls_split base edge
  change controls = _ at hsplit
  rw [← hsplit] at hfold
  rw [cai_fu_cor76_fold_tables base hleft hright hplane] at hfold
  rw [htake] at hfold
  rw [hbaseLength] at hfold
  simpa only [Nat.mul_add] using hfold

/-- In the explicit enlarged variable row, a new unary leaf is
followed by the old successor of its source occurrence. -/
theorem caiFuCor76LeafTarget_newLeft_atPort
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (row : Fin base.left.length)
    (port : Fin (base.left.get row).ports.length) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * (base.edgeCount +
          ((base.left.get row).ports.get port).val)]? =
      some (2 * ((base.left.get row).nextPort port).val) := by
  let target := caiFuCor76LeafGeometryCode base
  let targetLeft := caiFuCor76LeafCode_leftIncidence
    base (fun _ => 0) hleft
  let targetRight := caiFuCor76LeafCode_rightIncidence
    base (fun _ => 0) hright
  let targetRow : Fin target.left.length :=
    ⟨row.val, by
      change row.val < (caiFuCor76LeafCode base (fun _ => 0)).left.length
      simpa only [caiFuCor76LeafCode_left_length] using row.isLt⟩
  have hrow : target.left.get targetRow =
      caiFuCor76LeafLeftRow base (base.left.get row) :=
    caiFuCor76LeafCode_leftRow base (fun _ => 0) row
  let sourcePort : Fin
      (caiFuCor76LeafLeftRow base (base.left.get row)).ports.length :=
    ⟨2 * port.val + 1, by rw [caiFuCor76LeafLeftRow_ports_length]; omega⟩
  let targetPort : Fin (target.left.get targetRow).ports.length :=
    Fin.cast (congrArg (fun current => current.ports.length) hrow).symm
      sourcePort
  have htarget := markerMapNumericTables_toMapCode_left_port
    target (canonicalRotation target targetLeft targetRight)
    (canonicalRotation_matches target targetLeft targetRight)
    targetRow targetPort
  have hcurrent : (target.left.get targetRow).ports.get targetPort =
      caiFuCor76LeafEdge base ((base.left.get row).ports.get port) := by
    simpa [target, targetRow, targetPort, sourcePort,
      caiFuCor76LeafGeometryCode, caiFuCor76LeafCode, Fin.cast] using
      caiFuCor76LeafLeftRow_getLeaf base (base.left.get row) port
  have hnext : (target.left.get targetRow).nextPort targetPort =
      caiFuCor76OldEdge base ((base.left.get row).nextPort port) := by
    exact (row_nextPort_cast hrow sourcePort).trans
      (caiFuCor76LeafLeftRow_nextLeaf base (base.left.get row) port)
  rw [hcurrent, hnext] at htarget
  change (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[_]? = _ at htarget
  simpa [caiFuCor76OldEdge, caiFuCor76LeafEdge,
    Nat.add_comm] using htarget

/-- The new left half of the target rotation table agrees with
the certified planar unary-leaf schedule at every source edge. -/
theorem caiFuCor76LeafLeftRotation_new
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * (base.edgeCount + edge.val)]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * (base.edgeCount + edge.val)]? := by
  let position := (sidePortEquiv base.left hleft).symm edge
  have hedge : (base.left.get position.1).ports.get position.2 = edge := by
    change (sidePortEquiv base.left hleft) position = edge
    exact Equiv.apply_symm_apply _ edge
  have htarget := caiFuCor76LeafTarget_newLeft_atPort
    base hleft hright position.1 position.2
  have hbase := markerMapNumericTables_toMapCode_left_port
    base (canonicalRotation base hleft hright)
    (canonicalRotation_matches base hleft hright)
    position.1 position.2
  rw [hedge] at htarget hbase
  exact (htarget.trans hbase.symm).trans
    (caiFuCor76LeafSchedule_newLeft
      base hleft hright hplane edge).symm

/-- The entire even-dart half of the explicit target rotation table
agrees with the planar leaf schedule. -/
theorem caiFuCor76LeafLeftRotation_all
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (edge : Fin (caiFuCor76LeafGeometryCode base).edgeCount) :
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * edge.val]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * edge.val]? := by
  refine Fin.addCases (motive := fun current =>
    (markerMapNumericTables
      (caiFuCor76TargetMap base hleft hright)).1[
        2 * current.val]? =
      (markerMapNumericTables
        ((caiFuCor76LeafSchedule base).build base.edgeCount
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * current.val]?) ?_ ?_ edge
  · intro old
    exact caiFuCor76LeafLeftRotation_old
      base hleft hright hplane old
  · intro old
    exact caiFuCor76LeafLeftRotation_new
      base hleft hright hplane old

end SymPlGH.Bridge
