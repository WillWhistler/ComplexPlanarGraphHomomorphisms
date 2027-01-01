module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordIncidenceCount

/-!
# Unit incidence after attaching one binary pair row

The two new edges occur once on each side.  Every old edge keeps its
unique left and right incidence.  The two left insertions require
distinct selected variable rows; the right row is appended directly.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement

private theorem lifted_side_ports (base : RawCode) :
    sidePorts (pairChordLiftedLeftRows base) =
      (sidePorts base.left).map (pairChordOldEdge base) := by
  simp [sidePorts, pairChordLiftedLeftRows,
    List.flatMap_map, List.map_flatMap]

private theorem lifted_old_count (base : RawCode)
    (edge : Fin base.edgeCount) :
    (sidePorts (pairChordLiftedLeftRows base)).count
      (pairChordOldEdge base edge) =
      (sidePorts base.left).count edge := by
  rw [lifted_side_ports]
  exact List.count_map_of_injective _ _
    (Fin.castAdd_injective base.edgeCount 2) edge

private theorem lifted_new_count (base : RawCode) (index : Fin 2) :
    (sidePorts (pairChordLiftedLeftRows base)).count
      (Fin.natAdd base.edgeCount index) = 0 := by
  rw [lifted_side_ports]
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨old, _, hval⟩ := List.mem_map.mp h
  have heq := congrArg finSumFinEquiv.symm hval
  simp [pairChordOldEdge] at heq

end SymPlGH.Bridge

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- The number of left occurrences of each edge after the insertion: old edges keep their count and
    each new edge occurs once. -/
theorem PairChordSelectedRows.leftCount
    {base : RawCode} (sites : PairChordSelectedRows base)
    (edge : Fin (base.edgeCount + 2)) :
    (sidePorts sites.rawCode.left).count edge =
      ((sidePorts base.left).map (pairChordOldEdge base)).count edge +
        (if edge = pairChordFirstEdge base then 1 else 0) +
        (if edge = pairChordSecondEdge base then 1 else 0) := by
  let old := pairChordLiftedLeftRows base
  let first : Fin old.length :=
    ⟨sites.firstRow.val, by simp [old, pairChordLiftedLeftRows]⟩
  let middle := pairChordInsertRow old first sites.firstPort.val
    (pairChordFirstEdge base)
  let second : Fin middle.length :=
    ⟨sites.secondRow.val, by
      simp [middle, old, pairChordInsertRow, pairChordLiftedLeftRows]⟩
  have hfirst : sites.firstPort.val < (old.get first).ports.length := by
    simp [old, first, pairChordLiftedLeftRows]
  have hne : first.val ≠ second.val := by
    intro h
    exact sites.differentRows (Fin.ext h)
  have hsecond : sites.secondPort.val < (middle.get second).ports.length := by
    simp [middle, second, pairChordInsertRow,
      List.getElem_set_of_ne hne, old, pairChordLiftedLeftRows]
  have hfirstCount := sidePorts_insertRow_count old first
    sites.firstPort.val (pairChordFirstEdge base) edge hfirst
  have hsecondCount := sidePorts_insertRow_count middle second
    sites.secondPort.val (pairChordSecondEdge base) edge hsecond
  change (sidePorts (pairChordInsertRow middle second
    sites.secondPort.val (pairChordSecondEdge base))).count edge = _
  rw [hsecondCount, hfirstCount, lifted_side_ports]

end SymPlGH.Bridge

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- If every edge of the base code occurs once on the left, the same holds after the insertion. -/
theorem PairChordSelectedRows.leftIncidence
    {base : RawCode} (sites : PairChordSelectedRows base)
    (hbase : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin sites.rawCode.edgeCount) :
    (sidePorts sites.rawCode.left).count edge = 1 := by
  obtain ⟨old | new, rfl⟩ := finSumFinEquiv.surjective edge
  · have hfirst : pairChordOldEdge base old ≠ pairChordFirstEdge base := by
      intro h
      have heq := congrArg finSumFinEquiv.symm h
      simp [pairChordOldEdge, pairChordFirstEdge] at heq
    have hsecond : pairChordOldEdge base old ≠ pairChordSecondEdge base := by
      intro h
      have heq := congrArg finSumFinEquiv.symm h
      simp [pairChordOldEdge, pairChordSecondEdge] at heq
    change (sidePorts sites.rawCode.left).count (pairChordOldEdge base old) = 1
    rw [sites.leftCount]
    rw [← lifted_side_ports, lifted_old_count]
    simp [hfirst, hsecond, hbase old]
  · fin_cases new
    · change (sidePorts sites.rawCode.left).count (pairChordFirstEdge base) = 1
      rw [sites.leftCount]
      have hzero := lifted_new_count base (0 : Fin 2)
      rw [lifted_side_ports] at hzero
      simpa [pairChordFirstEdge, pairChordSecondEdge,
        finSumFinEquiv] using hzero
    · change (sidePorts sites.rawCode.left).count (pairChordSecondEdge base) = 1
      rw [sites.leftCount]
      have hzero := lifted_new_count base (1 : Fin 2)
      rw [lifted_side_ports] at hzero
      simpa [pairChordFirstEdge, pairChordSecondEdge,
        finSumFinEquiv] using hzero

end SymPlGH.Bridge

namespace SymPlGH.Bridge
open SymPlGH.Statement

/-- The right side ports of the pair chord code are the renamed old ones followed by the two chord
    edges. -/
theorem PairChordSelectedRows.right_side_ports
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sidePorts sites.rawCode.right =
      (sidePorts base.right).map (pairChordOldEdge base) ++
        [pairChordFirstEdge base, pairChordSecondEdge base] := by
  simp [PairChordSelectedRows.rawCode, sidePorts,
    List.flatMap_append, List.flatMap_map, List.map_flatMap]

/-- If every edge of the base code occurs once on the right, the same holds after the insertion. -/
theorem PairChordSelectedRows.rightIncidence
    {base : RawCode} (sites : PairChordSelectedRows base)
    (hbase : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin sites.rawCode.edgeCount) :
    (sidePorts sites.rawCode.right).count edge = 1 := by
  rw [sites.right_side_ports]
  obtain ⟨old | new, rfl⟩ := finSumFinEquiv.surjective edge
  · have hfirst : pairChordOldEdge base old ≠ pairChordFirstEdge base := by
      intro h
      have heq := congrArg finSumFinEquiv.symm h
      simp [pairChordOldEdge, pairChordFirstEdge] at heq
    have hsecond : pairChordOldEdge base old ≠ pairChordSecondEdge base := by
      intro h
      have heq := congrArg finSumFinEquiv.symm h
      simp [pairChordOldEdge, pairChordSecondEdge] at heq
    change (List.count (pairChordOldEdge base old)
      ((sidePorts base.right).map (pairChordOldEdge base) ++
        [pairChordFirstEdge base, pairChordSecondEdge base])) = 1
    rw [List.count_append]
    have h := List.count_map_of_injective (sidePorts base.right)
      (pairChordOldEdge base) (Fin.castAdd_injective base.edgeCount 2) old
    rw [h, hbase old]
    have hfirst' : pairChordFirstEdge base ≠ pairChordOldEdge base old := Ne.symm hfirst
    have hsecond' : pairChordSecondEdge base ≠ pairChordOldEdge base old := Ne.symm hsecond
    simp [hfirst', hsecond']
  · fin_cases new
    · change (List.count (pairChordFirstEdge base)
        ((sidePorts base.right).map (pairChordOldEdge base) ++
          [pairChordFirstEdge base, pairChordSecondEdge base])) = 1
      rw [List.count_append]
      have hzero : ((sidePorts base.right).map
          (pairChordOldEdge base)).count (pairChordFirstEdge base) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro h
        obtain ⟨old, _, heq⟩ := List.mem_map.mp h
        have hc := congrArg finSumFinEquiv.symm heq
        simp [pairChordOldEdge, pairChordFirstEdge] at hc
      simpa [pairChordFirstEdge, pairChordSecondEdge] using hzero
    · change (List.count (pairChordSecondEdge base)
        ((sidePorts base.right).map (pairChordOldEdge base) ++
          [pairChordFirstEdge base, pairChordSecondEdge base])) = 1
      rw [List.count_append]
      have hzero : ((sidePorts base.right).map
          (pairChordOldEdge base)).count (pairChordSecondEdge base) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro h
        obtain ⟨old, _, heq⟩ := List.mem_map.mp h
        have hc := congrArg finSumFinEquiv.symm heq
        simp [pairChordOldEdge, pairChordSecondEdge] at hc
      simpa [pairChordFirstEdge, pairChordSecondEdge] using hzero

end SymPlGH.Bridge
