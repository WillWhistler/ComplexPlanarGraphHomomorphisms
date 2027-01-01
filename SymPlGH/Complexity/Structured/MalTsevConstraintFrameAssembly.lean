module

public import SymPlGH.Complexity.Structured.MalTsevConstraintPinnedClass

/-!
# Semantic assembly of one inserted constraint frame

The all-candidate construction processes every printed `U_i` row.
For each anchor row it pins the preceding prefix, then prints the
filtered projected closure. The union over coordinates, plus one
base witness list for the nullary case, is a common-prefix frame of
the updated relation.

This file specifies the assembly and proves the frame property. A
later source-paid outer router must realize the nested `flatMap`s
with physical marker and witness lists.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- The class rows of the frame after inserting a constraint. -/
noncomputable def malTsevConstraintClassRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (coordinate : Fin n)
    (anchorRow : List (Fin d)) :
    List (List (Fin d)) :=
  let anchor := malTsevRowTuple default n anchorRow
  let entries := (List.ofFn anchor).mapIdx
    fun index value => (index, value)
  let pinnedRows :=
    ((malTsevPrefixPinFoldProgram d default
      operation).run
        ((markers, rows),
          entries.take coordinate.val)).2
  (malTsevConstraintCoordinateWitnessProgram d
    indices.length default operation).run
      ((indices, allowed),
        (coordinate.val, pinnedRows))

/-- The frame rows available for the constraint, restricted to the allowed tuples. -/
noncomputable def malTsevConstraintAvailableRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (coordinate : Fin n) :
    List (List (Fin d)) :=
  (malTsevConstraintCoordinateWitnessProgram d
    indices.length default operation).run
      ((indices, allowed),
        (coordinate.val, rows))

/-- All-candidate frame rows for one inserted constraint. The pure
definition is an exact specification for an outer TM2 router. -/
noncomputable def malTsevConstraintFrameRows
    (d n : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d))) :
    List (List (Fin d)) :=
  let base :=
    (malTsevConstraintProjectedWitnessProgram d
      indices.length default operation).run
        ((indices, allowed), rows)
  let classes := (List.finRange n).flatMap fun coordinate =>
    (malTsevConstraintAvailableRows default operation
      rows indices allowed coordinate).flatMap fun anchorRow =>
        malTsevConstraintClassRows default operation
          markers rows indices allowed coordinate anchorRow
  base ++ classes

/-- For a Mal'tsev operation preserving the relation and the constraint, inserting the constraint
    into a frame of the relation gives a frame of the relation restricted by the constraint. -/
theorem malTsevConstraintFrameRows_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (allowed : List (List (Fin d)))
    (hupdatedPreserves : SymPlGH.PreservesRelation
      operation
        (fun tuple : Fin n → Fin d =>
          relation tuple ∧
          malTsevProjectedKey default indices
            (List.ofFn tuple) ∈ allowed)) :
    MalTsevFrame
      (fun tuple : Fin n → Fin d =>
        relation tuple ∧
        malTsevProjectedKey default indices
          (List.ofFn tuple) ∈ allowed)
      (fun tuple => List.ofFn tuple ∈
        malTsevConstraintFrameRows d n default
          operation markers rows indices allowed) := by
  let updated : (Fin n → Fin d) → Prop :=
    fun tuple => relation tuple ∧
      malTsevProjectedKey default indices
        (List.ofFn tuple) ∈ allowed
  let base :=
    (malTsevConstraintProjectedWitnessProgram d
      indices.length default operation).run
        ((indices, allowed), rows)
  let classes := (List.finRange n).flatMap fun coordinate =>
    (malTsevConstraintAvailableRows default operation
      rows indices allowed coordinate).flatMap fun anchorRow =>
        malTsevConstraintClassRows default operation
          markers rows indices allowed coordinate anchorRow
  have hbaseSound : ∀ row ∈ base,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧ updated tuple := by
    intro row hrow
    obtain ⟨tuple, hsame, hrelation, hallowed⟩ :=
      malTsevConstraintProjectedWitnessProgram_sound
        default operation relation hpreserves rows
          hrows hframe.subset indices allowed row hrow
    exact ⟨tuple, hsame, hrelation,
      by simpa only [← hsame] using hallowed⟩
  have hclassSound : ∀ row ∈ classes,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧ updated tuple := by
    intro row hrow
    obtain ⟨coordinate, _, hcoordinate⟩ :=
      List.mem_flatMap.mp hrow
    obtain ⟨anchorRow, _, hclassRow⟩ :=
      List.mem_flatMap.mp hcoordinate
    obtain ⟨tuple, hsame, hrelation, hallowed, _⟩ :=
      malTsevConstraintPinnedClass_sound
        default operation hmalTsev relation
          hpreserves markers hlen rows hrows
          hframe indices allowed coordinate
          (malTsevRowTuple default n anchorRow)
          row hclassRow
    exact ⟨tuple, hsame, hrelation,
      by simpa only [← hsame] using hallowed⟩
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    change List.ofFn tuple ∈ base ++ classes at htuple
    rcases List.mem_append.mp htuple with
      hbase | hclasses
    · obtain ⟨source, hsame, hsource⟩ :=
        hbaseSound _ hbase
      exact List.ofFn_injective hsame ▸ hsource
    · obtain ⟨source, hsame, hsource⟩ :=
        hclassSound _ hclasses
      exact List.ofFn_injective hsame ▸ hsource
  · intro tuple htuple
    have hkey : malTsevProjectedKey default indices
        (List.ofFn tuple) ∈
          base.map (malTsevProjectedKey default indices) :=
      (malTsevConstraintProjectedWitnessProgram_key_iff
        default operation hmalTsev relation hpreserves
          rows hrows hframe indices hindices allowed _).2
        ⟨tuple, htuple.1, rfl, htuple.2⟩
    obtain ⟨row, hrow, _⟩ := List.mem_map.mp hkey
    obtain ⟨source, hsame, _⟩ :=
      hbaseSound row hrow
    exact ⟨source,
      List.mem_append.mpr (Or.inl
        (hsame ▸ hrow))⟩
  · intro coordinate first second hfirst hsecond
      hprefix
    have hfirstKey : malTsevProjectedKey default
        (indices ++ [coordinate.val])
          (List.ofFn first) ∈
        (malTsevConstraintAvailableRows default
          operation rows indices allowed coordinate).map
          (malTsevProjectedKey default
            (indices ++ [coordinate.val])) :=
      malTsevConstraintCoordinateWitnessProgram_covers
        default operation hmalTsev relation
          hpreserves rows hrows hframe
          indices hindices allowed coordinate
          first hfirst.1 hfirst.2
    obtain ⟨anchorRow, hanchorRow,
      hanchorKey⟩ := List.mem_map.mp hfirstKey
    obtain ⟨anchor, hanchorEq,
      hanchorRelation, hanchorAllowed⟩ :=
      malTsevConstraintCoordinateWitnessProgram_sound
        default operation relation hpreserves
        rows hrows hframe.subset indices allowed
          coordinate.val anchorRow hanchorRow
    have hanchorUpdated : updated anchor := by
      refine ⟨hanchorRelation, ?_⟩
      simpa only [← hanchorEq] using hanchorAllowed
    have hanchorValue : anchor coordinate =
        first coordinate :=
      projectedKey_extended_same_coordinate
        default indices coordinate anchor first
          (by simpa only [← hanchorEq] using
            hanchorKey)
    have hpair : CoPrefixAt updated coordinate
        (anchor coordinate) (second coordinate) := by
      exact ⟨first, second, hfirst, hsecond,
        hanchorValue.symm, rfl,
        by
          intro earlier hearier
          exact hprefix earlier
            (Fin.lt_def.mp hearier)⟩
    have hreflex : CoPrefixAt updated coordinate
        (anchor coordinate) (anchor coordinate) :=
      coPrefixAt_refl anchor hanchorUpdated rfl
    have hfirstClass :=
      malTsevConstraintPinnedClass_covers
        default operation hmalTsev relation
          hpreserves markers hlen rows hrows
          hframe indices hindices allowed
          hupdatedPreserves coordinate anchor
          hanchorUpdated (anchor coordinate)
            hreflex
    have hsecondClass :=
      malTsevConstraintPinnedClass_covers
        default operation hmalTsev relation
          hpreserves markers hlen rows hrows
          hframe indices hindices allowed
          hupdatedPreserves coordinate anchor
          hanchorUpdated (second coordinate)
            hpair
    obtain ⟨witnessFirst, hwfirst, _, _,
      hwfirstValue, hwfirstPrefix⟩ := hfirstClass
    obtain ⟨witnessSecond, hwsecond, _, _,
      hwsecondValue, hwsecondPrefix⟩ := hsecondClass
    have htypedAnchor :
        malTsevRowTuple default n anchorRow =
          anchor := by
      have hrowLength : anchorRow.length = n := by
        rw [hanchorEq]
        simp
      apply List.ofFn_injective
      calc
        List.ofFn
            (malTsevRowTuple default n anchorRow) =
          anchorRow :=
            malTsevRowTuple_ofFn default anchorRow
              hrowLength
        _ = List.ofFn anchor := hanchorEq
    have hclassFirst : List.ofFn witnessFirst ∈
        malTsevConstraintClassRows default
          operation markers rows indices allowed
          coordinate anchorRow := by
      simpa only [malTsevConstraintClassRows,
        htypedAnchor] using hwfirst
    have hclassSecond : List.ofFn witnessSecond ∈
        malTsevConstraintClassRows default
          operation markers rows indices allowed
          coordinate anchorRow := by
      simpa only [malTsevConstraintClassRows,
        htypedAnchor] using hwsecond
    have hinClasses (witness : Fin n → Fin d)
        (h : List.ofFn witness ∈
          malTsevConstraintClassRows default
            operation markers rows indices allowed
              coordinate anchorRow) :
        List.ofFn witness ∈ classes := by
      apply List.mem_flatMap.mpr
      refine ⟨coordinate, List.mem_finRange _, ?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨anchorRow, hanchorRow, h⟩
    refine ⟨witnessFirst, witnessSecond,
      List.mem_append.mpr
        (Or.inr (hinClasses witnessFirst hclassFirst)),
      List.mem_append.mpr
        (Or.inr (hinClasses witnessSecond hclassSecond)),
      ?_, hwsecondValue, ?_⟩
    · exact hwfirstValue.trans hanchorValue
    · intro earlier hearier
      exact (hwfirstPrefix earlier
        (Fin.lt_def.mpr hearier)).trans
          (hwsecondPrefix earlier
            (Fin.lt_def.mpr hearier)).symm

/-- The pure insertion assembly keeps complete assignment rows.
This separate invariant is needed when the result is fed into the
next constraint insertion. -/
theorem malTsevConstraintFrameRows_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈ malTsevConstraintFrameRows d n
      default operation markers rows indices allowed) :
    row.length = n := by
  let base :=
    (malTsevConstraintProjectedWitnessProgram d
      indices.length default operation).run
        ((indices, allowed), rows)
  let classes := (List.finRange n).flatMap fun coordinate =>
    (malTsevConstraintAvailableRows default operation
      rows indices allowed coordinate).flatMap fun anchorRow =>
        malTsevConstraintClassRows default operation
          markers rows indices allowed coordinate anchorRow
  change row ∈ base ++ classes at hrow
  rcases List.mem_append.mp hrow with
    hbase | hclasses
  · obtain ⟨tuple, hsame, _, _⟩ :=
      malTsevConstraintProjectedWitnessProgram_sound
        default operation relation hpreserves rows
          hrows hframe.subset indices allowed row hbase
    rw [hsame]
    simp
  · obtain ⟨coordinate, _, hcoordinate⟩ :=
      List.mem_flatMap.mp hclasses
    obtain ⟨anchorRow, _, hclassRow⟩ :=
      List.mem_flatMap.mp hcoordinate
    obtain ⟨tuple, hsame, _, _, _⟩ :=
      malTsevConstraintPinnedClass_sound
        default operation hmalTsev relation
          hpreserves markers hlen rows hrows
          hframe indices allowed coordinate
          (malTsevRowTuple default n anchorRow)
          row hclassRow
    rw [hsame]
    simp

end SymPlGH.Complexity.Structured
