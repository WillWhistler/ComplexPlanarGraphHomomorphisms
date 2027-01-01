module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotSelector

/-!
# Correctness of the active prime-power pivot selector

Every selected witness is a physical coefficient in the declared
active block. A strict sub-exponent minimum is nonzero, and its
valuation is no larger than any other active coefficient valuation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured

/-- A physically enumerated coefficient has an actual row and column
index in the source dense matrix. -/
theorem denseCoefficientPositions_mem
    (system : DenseSystemWord)
    (entry : ℕ × (ℕ × ℕ))
    (hentry : entry ∈ denseCoefficientPositions system) :
    ∃ (row : ℕ) (hrow : row < system.2.length)
      (column : ℕ)
      (hcolumn : column < system.2[row].1.length),
      entry = (row, (column, system.2[row].1[column])) := by
  unfold denseCoefficientPositions
    nestedFramedPositions at hentry
  obtain ⟨rowEntries, hrowEntries, hposition⟩ :=
    List.mem_flatten.mp hentry
  obtain ⟨row, hrow, rfl⟩ :=
    List.mem_mapIdx.mp hrowEntries
  obtain ⟨column, hcolumn, rfl⟩ :=
    List.mem_mapIdx.mp hposition
  refine ⟨row, ?_, column, ?_, ?_⟩
  · simpa only [List.length_map] using hrow
  · simpa only [List.getElem_map] using hcolumn
  · simp

/-- Every in-range dense coefficient frame is enumerated once in
row-major order. -/
theorem denseCoefficientPositions_contains
    (system : DenseSystemWord)
    (row column : ℕ)
    (hrow : row < system.2.length)
    (hcolumn : column < system.2[row].1.length) :
    (row, (column, system.2[row].1[column])) ∈
      denseCoefficientPositions system := by
  unfold denseCoefficientPositions nestedFramedPositions
  apply List.mem_flatten.mpr
  have hrowMapped : row < (system.2.map Prod.fst).length := by
    simpa only [List.length_map] using hrow
  refine ⟨(system.2.map Prod.fst)[row].mapIdx
      fun column value => (row, (column, value)), ?_, ?_⟩
  · apply List.mem_mapIdx.mpr
    refine ⟨row, ?_, rfl⟩
    simpa only [List.length_map] using hrow
  · apply List.mem_mapIdx.mpr
    refine ⟨column, ?_, ?_⟩
    · simpa only [List.getElem_map] using hcolumn
    · simp

/-- The finite table agrees with the mathematical valuation on every
active coefficient of a canonical dense word. -/
theorem densePivotTag_at_active
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (row column : ℕ)
    (hrow : row < system.2.length)
    (hcolumn : column < system.2[row].1.length)
    (hrowActive : start ≤ row)
    (hcolumnActive : start ≤ column) :
    densePivotTag p exponent start
        (row, (column, system.2[row].1[column])) =
      truncatedPVal p exponent system.2[row].1[column] := by
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrow)
  have hbound : system.2[row].1[column] < p ^ exponent :=
    hrowValid.2.2 _ (List.getElem_mem hcolumn)
  simp [densePivotTag, hrowActive, hcolumnActive,
    fixedTruncatedPValProgram_canonical p exponent _ hbound]

private theorem foldl_min_mem
    (start : ℕ) (values : List ℕ) :
    values.foldl min start ∈ start :: values := by
  induction values generalizing start with
  | nil => simp
  | cons value tail ih =>
    simp only [List.foldl_cons]
    rcases le_total start value with h | h
    · rw [min_eq_left h]
      rcases List.mem_cons.mp (ih start) with hfirst | htail
      · simp [hfirst]
      · exact List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ htail)
    · rw [min_eq_right h]
      exact List.mem_cons_of_mem _ (ih value)

private theorem foldl_min_le_start
    (start : ℕ) (values : List ℕ) :
    values.foldl min start ≤ start := by
  induction values generalizing start with
  | nil => exact le_refl _
  | cons value tail ih =>
      exact (ih (min start value)).trans (min_le_left _ _)

private theorem foldl_min_le_mem
    (start value : ℕ) (values : List ℕ)
    (hmem : value ∈ values) :
    values.foldl min start ≤ value := by
  induction values generalizing start with
  | nil => simp at hmem
  | cons head tail ih =>
      rcases List.mem_cons.mp hmem with h | h
      · subst value
        have hle := foldl_min_le_start (min start head) tail
        exact hle.trans (min_le_right _ _)
      · exact ih (min start head) h

/-- The mathematical list read by the source-paid minimum machine. -/
noncomputable def densePivotTagged
    (p exponent start : ℕ) (system : DenseSystemWord) :
    List (ℕ × (ℕ × (ℕ × ℕ))) :=
  (denseCoefficientPositions system).map fun entry =>
    (densePivotTag p exponent start entry, entry)

/-- The least tagged pivot of the active prime power. -/
noncomputable def densePivotMinimum
    (p exponent start : ℕ) (system : DenseSystemWord) : ℕ :=
  ((densePivotTagged p exponent start system).map Prod.fst).foldl
    min exponent

/-- The least masked valuation is at most the valuation of any
physically present active coefficient. -/
theorem densePivotMinimum_le_active
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (row column : ℕ)
    (hrow : row < system.2.length)
    (hcolumn : column < system.2[row].1.length)
    (hrowActive : start ≤ row)
    (hcolumnActive : start ≤ column) :
    densePivotMinimum p exponent start system ≤
      truncatedPVal p exponent system.2[row].1[column] := by
  let entry : ℕ × (ℕ × ℕ) :=
    (row, (column, system.2[row].1[column]))
  have hentry : entry ∈ denseCoefficientPositions system :=
    denseCoefficientPositions_contains system row column
      hrow hcolumn
  have htag : (densePivotTag p exponent start entry, entry) ∈
      densePivotTagged p exponent start system :=
    List.mem_map.mpr ⟨entry, hentry, rfl⟩
  have hvalue : densePivotTag p exponent start entry ∈
      (densePivotTagged p exponent start system).map Prod.fst :=
    List.mem_map.mpr ⟨_, htag, rfl⟩
  have hminimum := foldl_min_le_mem exponent _ _ hvalue
  rw [densePivotTag_at_active p exponent start system
    hvalid row column hrow hcolumn hrowActive hcolumnActive] at hminimum
  exact hminimum

private theorem selectedMinimumTag_mem
    (exponent : ℕ)
    (tags : List (ℕ × (ℕ × (ℕ × ℕ))))
    (hstrict : (tags.map Prod.fst).foldl min exponent <
      exponent) :
    let least := (tags.map Prod.fst).foldl min exponent
    (least,
      (tags[(tags.map Prod.fst).idxOf least]?.getD
        (exponent, (0, (0, 0)))).2) ∈ tags := by
  let values := tags.map Prod.fst
  let least := values.foldl min exponent
  have hleast : least ∈ values := by
    rcases List.mem_cons.mp
        (foldl_min_mem exponent values) with h | h
    · exact False.elim ((Nat.ne_of_lt hstrict) h)
    · exact h
  have hindexValues : values.idxOf least < values.length :=
    List.idxOf_lt_length_iff.mpr hleast
  have hindexTags : values.idxOf least < tags.length := by
    simpa [values] using hindexValues
  have htagFirst : tags[values.idxOf least].1 = least := by
    have hget := List.getElem_idxOf hindexValues
    simpa only [values, List.getElem_map] using hget
  have hmem : tags[values.idxOf least] ∈ tags :=
    List.getElem_mem hindexTags
  dsimp only
  rw [List.getElem?_eq_getElem hindexTags, Option.getD_some]
  change (least, tags[values.idxOf least].2) ∈ tags
  convert hmem using 1
  exact Prod.ext htagFirst.symm rfl

/-- A strictly sub-exponent output names one physical coefficient
whose table valuation is exactly the returned minimum. -/
theorem densePivotSelectProgram_witness
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hstrict : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let result := (densePivotSelectProgram p exponent).run
      (start, system)
    result.2 ∈ denseCoefficientPositions system ∧
      densePivotTag p exponent start result.2 = result.1 := by
  let tags := densePivotTagged p exponent start system
  let least := densePivotMinimum p exponent start system
  let chosen := tags[(tags.map Prod.fst).idxOf least]?.getD
    (exponent, (0, (0, 0)))
  have hrun := densePivotSelectProgram_run p exponent start system
  have hout : (densePivotSelectProgram p exponent).run
      (start, system) = (least, chosen.2) := by
    simp [tags, least, chosen, densePivotTagged,
      densePivotMinimum]
  have hminimum : least < exponent := by
    simp only [hout] at hstrict
    exact hstrict
  have htag : (least, chosen.2) ∈ tags := by
    exact selectedMinimumTag_mem exponent tags hminimum
  obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp
    (show (least, chosen.2) ∈
      (denseCoefficientPositions system).map
        (fun entry => (densePivotTag p exponent start entry, entry))
      from htag)
  have htagValue : densePivotTag p exponent start entry = least :=
    congrArg Prod.fst heq
  have htagEntry : entry = chosen.2 :=
    congrArg Prod.snd heq
  rw [hout]
  exact ⟨htagEntry ▸ hentry,
    htagEntry ▸ htagValue⟩

/-- A strict minimum selects a nonzero active matrix entry. Its
truncated valuation is minimal among every active coefficient. -/
theorem densePivotSelectProgram_minimal
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstrict : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let result := (densePivotSelectProgram p exponent).run
      (start, system)
    ∃ (row : ℕ) (hrow : row < system.2.length)
      (column : ℕ)
      (hcolumn : column < system.2[row].1.length),
      result.2 = (row, (column, system.2[row].1[column])) ∧
      start ≤ row ∧ start ≤ column ∧
      system.2[row].1[column] ≠ 0 ∧
      truncatedPVal p exponent system.2[row].1[column] =
        result.1 ∧
      ∀ otherRow : ℕ,
        ∀ (hotherRow : otherRow < system.2.length),
          ∀ otherColumn : ℕ,
            ∀ (hotherColumn :
              otherColumn < system.2[otherRow].1.length),
              start ≤ otherRow → start ≤ otherColumn →
                result.1 ≤ truncatedPVal p exponent
                  system.2[otherRow].1[otherColumn] := by
  let result := (densePivotSelectProgram p exponent).run
    (start, system)
  have hwitness := densePivotSelectProgram_witness
    p exponent start system hstrict
  obtain ⟨row, hrow, column, hcolumn, hentry⟩ :=
    denseCoefficientPositions_mem system result.2 hwitness.1
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrow)
  have hactive : start ≤ row ∧ start ≤ column := by
    by_contra hnot
    have htag : densePivotTag p exponent start
        (row, (column, system.2[row].1[column])) =
          exponent := by
      simp [densePivotTag, hnot]
    rw [← hentry, hwitness.2] at htag
    exact (Nat.ne_of_lt hstrict) htag
  have hvaluation : truncatedPVal p exponent
      system.2[row].1[column] = result.1 := by
    rw [← densePivotTag_at_active p exponent start system
      hvalid row column hrow hcolumn hactive.1 hactive.2]
    rw [← hentry]
    exact hwitness.2
  have hnonzero : system.2[row].1[column] ≠ 0 := by
    intro hzero
    have heq : result.1 = exponent := by
      simpa [hzero, truncatedPVal] using hvaluation.symm
    exact (Nat.ne_of_lt hstrict) heq
  refine ⟨row, hrow, column, hcolumn,
    hentry, hactive.1, hactive.2, hnonzero,
    hvaluation, ?_⟩
  intro otherRow hotherRow otherColumn hotherColumn
    hotherRowActive hotherColumnActive
  have hresultLeast : result.1 =
      densePivotMinimum p exponent start system := by
    simp [result, densePivotSelectProgram_run,
      densePivotMinimum, densePivotTagged]
  rw [hresultLeast]
  exact densePivotMinimum_le_active p exponent start
    system hvalid otherRow otherColumn hotherRow hotherColumn
      hotherRowActive hotherColumnActive

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
