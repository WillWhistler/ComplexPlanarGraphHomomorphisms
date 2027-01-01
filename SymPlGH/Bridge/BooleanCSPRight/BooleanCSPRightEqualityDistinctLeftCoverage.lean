module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySourceRightCoverage

/-!
# Variable-shore incidence coverage after distinct EQ₂ fusion

The two old variable rows have their selected ports removed, undergo
cyclic cuts, and are concatenated into the retained row. The second
variable becomes an empty placeholder. The elementary finite-sum
identity below shows this row move preserves every surviving edge's
multiplicity, even when either old row had repeated other constraints.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

private theorem sum_move_two_rows
    {n : ℕ} (f : Fin n → ℕ) (first second : Fin n)
    (hne : first ≠ second) :
    (∑ index : Fin n,
      if index = first then f first + f second
      else if index = second then 0 else f index) =
      ∑ index : Fin n, f index := by
  let g : Fin n → ℕ := fun index =>
    if index = first then f first + f second
    else if index = second then 0 else f index
  have hpoint (index : Fin n) :
      g index + (if index = second then f second else 0) =
        f index + (if index = first then f second else 0) := by
    by_cases hfirst : index = first
    · subst index
      simp [g, hne]
    · by_cases hsecond : index = second
      · subst index
        simp [g, hfirst]
      · simp [g, hfirst, hsecond]
  have hsum :
      (∑ index : Fin n, g index) + f second =
        (∑ index : Fin n, f index) + f second := by
    calc
      (∑ index : Fin n, g index) + f second =
          ∑ index : Fin n,
            (g index + if index = second then f second else 0) := by
              rw [Finset.sum_add_distrib]
              simp
      _ = ∑ index : Fin n,
          (f index + if index = first then f second else 0) := by
            apply Finset.sum_congr rfl
            intro index _
            exact hpoint index
      _ = (∑ index : Fin n, f index) + f second := by
            rw [Finset.sum_add_distrib]
            simp
  exact Nat.add_right_cancel hsum

/-- A cyclic cut after the selected incidence edge changes only the
start of the row, so every surviving edge has the same multiplicity. -/
theorem rightEqualityCutAfterPort_count
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) (selected : Fin edgeCount)
    (edge : Fin (edgeCount - 2)) :
    (rightEqualityCutAfterPort edgeCount blockStart hbinary
      ports selected).count edge =
      (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).count
        edge :=
  (rightEqualityCutAfterPort_perm_surviving
    edgeCount blockStart hbinary ports selected).count_eq edge

/-- Before using any source validity, the distinct-variable row splice
preserves the count of every surviving physical edge on the left shore.
The empty retained slot contributes zero and the two cut rows contribute
exactly their two original multiplicities. -/
theorem rightEqualityPhysicalSpliceCode_leftCountOfEdge
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (edge : Fin (base.edgeCount - 2)) :
    (sidePorts (rightEqualityPhysicalSpliceCode base blockStart
      hbinary selected first second).left).count edge =
      (rightEqualitySurvivingPorts base.edgeCount blockStart
        hbinary (sidePorts base.left)).count edge := by
  classical
  let f : Fin base.left.length → ℕ := fun index =>
    (rightEqualitySurvivingPorts base.edgeCount blockStart hbinary
      (base.left.get index).ports).count edge
  have hbase :
      (rightEqualitySurvivingPorts base.edgeCount blockStart hbinary
        (sidePorts base.left)).count edge =
      ∑ index : Fin base.left.length, f index := by
    rw [rightEqualitySurvivingPorts, sidePorts,
      List.flatMap_def,
      List.filterMap_flatten, List.count_flatten]
    simp only [List.map_map, Function.comp_def]
    have hmap :
        (base.left.map fun row =>
          (row.ports.filterMap
            (rightEqualitySurvivingPort base.edgeCount blockStart hbinary)).count edge) =
        List.ofFn f := by
      calc
        _ = List.map (fun row =>
            (row.ports.filterMap
              (rightEqualitySurvivingPort base.edgeCount blockStart hbinary)).count edge)
              (List.ofFn base.left.get) := by rw [List.ofFn_get]
        _ = List.ofFn f := by
          rw [List.map_ofFn]
          rfl
    rw [hmap, List.sum_ofFn]
  rw [hbase]
  change (sidePorts (rightEqualitySpliceLeftRows base
    blockStart hbinary first second)).count edge = _
  rw [sidePorts, List.flatMap_def, List.count_flatten]
  simp only [rightEqualitySpliceLeftRows,
    List.map_ofFn, List.sum_ofFn]
  calc
    (∑ index : Fin base.left.length,
        (List.count edge ∘ Row.ports ∘
          fun index => if index = first then
            { label := (base.left.get first).label,
              ports :=
                rightEqualityCutAfterPort base.edgeCount blockStart hbinary
                  (base.left.get first).ports ⟨blockStart, by omega⟩ ++
                rightEqualityCutAfterPort base.edgeCount blockStart hbinary
                  (base.left.get second).ports ⟨blockStart + 1, hbinary⟩ }
          else if index = second then
            { label := (base.left.get second).label, ports := [] }
          else rightEqualitySurvivingRow base.edgeCount blockStart hbinary
            (base.left.get index)) index) =
      ∑ index : Fin base.left.length,
        if index = first then f first + f second
        else if index = second then 0 else f index := by
          apply Finset.sum_congr rfl
          intro index _
          by_cases hfirst : index = first
          · subst index
            simp [f, rightEqualityCutAfterPort_count]
          · by_cases hsecond : index = second
            · subst index
              simp [hfirst]
            · simp [f, hfirst, hsecond,
                rightEqualitySurvivingRow]
    _ = _ := sum_move_two_rows f first second hne

/-- Complete left incidence is inherited from the old code after the
distinct-variable row splice. -/
theorem rightEqualityPhysicalSpliceCode_leftIncidence
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin (base.edgeCount - 2)) :
    (sidePorts (rightEqualityPhysicalSpliceCode base blockStart
      hbinary selected first second).left).count edge = 1 := by
  rw [rightEqualityPhysicalSpliceCode_leftCountOfEdge
    base blockStart hbinary selected first second hne edge]
  exact rightEqualitySurvivingPorts_count_one
    base.edgeCount blockStart hbinary (sidePorts base.left) hleft edge

/-- The actual checked CSP incidence source supplies the old
once-per-edge law and the two distinct variable rows. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_leftIncidence
    (P : SymPlGH.Statement.Presentation 2)
    (language : SymPlGH.Problem.WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hne : first ≠ second)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (edge : Fin (input.spliceEqualityCode P language
      selected first second hscope).edgeCount) :
    (sidePorts (input.spliceEqualityCode P language
      selected first second hscope).left).count edge = 1 := by
  let raw := input.val.2
  let selectedRow : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let firstRow : Fin raw.left.length :=
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
  let secondRow : Fin raw.left.length :=
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩
  have hrows : firstRow ≠ secondRow := by
    intro heq
    apply hne
    apply Fin.ext
    simpa only [firstRow, secondRow] using congrArg Fin.val heq
  change (sidePorts (rightEqualityPhysicalSpliceCode raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope)
    selectedRow firstRow secondRow).left).count edge = 1
  exact rightEqualityPhysicalSpliceCode_leftIncidence
    raw (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope)
    selectedRow firstRow secondRow hrows
    (input.incidence_counts P language).1 edge

end SymPlGH.Bridge
