module

public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldCorrect
public import SymPlGH.Complexity.Structured.MalTsevConstraintCoordinateWitnessProgram
public import SymPlGH.Core.MalTsevCoPrefixTransport

/-!
# A physically pinned frame carries an updated co-prefix class

Fix an anchor in the updated relation and one coordinate. Pin its
earlier values in the old supplied frame, then compute the projected
constraint witnesses on `I ++ [i]`. A Mal'tsev transport in the
updated relation shows that this printed list contains every value
co-prefix connected to the anchor, with the anchor's earlier prefix.

The updated relation's preservation is an explicit hypothesis. The
semantic theorem here composes costed programs; it does not build the
outer input router.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Two tuples with the same projected key on `indices ++ [i]` agree at coordinate `i`. -/
theorem projectedKey_extended_same_coordinate
    {d n : ℕ} (default : Fin d)
    (indices : List ℕ) (coordinate : Fin n)
    (first second : Fin n → Fin d)
    (hkey : malTsevProjectedKey default
        (indices ++ [coordinate.val])
          (List.ofFn first) =
      malTsevProjectedKey default
        (indices ++ [coordinate.val])
          (List.ofFn second)) :
    first coordinate = second coordinate := by
  have hlast := congrArg
    (fun key : List (Fin d) =>
      key[indices.length]?) hkey
  simpa [malTsevProjectedKey] using hlast

/-- Every row produced by a pinned class calculation is a full
solution of the updated relation with the anchor's earlier prefix. -/
theorem malTsevConstraintPinnedClass_sound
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
    (coordinate : Fin n)
    (anchor : Fin n → Fin d)
    (row : List (Fin d))
    (hrow :
      let entries := (List.ofFn anchor).mapIdx
        fun index entry => (index, entry)
      let pinnedRows :=
        ((malTsevPrefixPinFoldProgram d default
          operation).run
            ((markers, rows),
              entries.take coordinate.val)).2
      row ∈
        (malTsevConstraintCoordinateWitnessProgram d
          indices.length default operation).run
            ((indices, allowed),
              (coordinate.val, pinnedRows))) :
    ∃ witness : Fin n → Fin d,
      row = List.ofFn witness ∧
      relation witness ∧
      malTsevProjectedKey default indices row ∈
        allowed ∧
      ∀ earlier : Fin n, earlier < coordinate →
        witness earlier = anchor earlier := by
  let entries := (List.ofFn anchor).mapIdx
    fun index entry => (index, entry)
  let pinnedRows :=
    ((malTsevPrefixPinFoldProgram d default
      operation).run
        ((markers, rows),
          entries.take coordinate.val)).2
  have hpinnedFrame : MalTsevFrame
      (MalTsevPinnedPrefix relation
        anchor coordinate.val)
      (fun tuple => List.ofFn tuple ∈ pinnedRows) :=
    malTsevPrefixPinFoldProgram_isFrame default
      operation hmalTsev relation hpreserves
        anchor markers hlen rows hrows hframe
          coordinate.val coordinate.isLt.le
  have hpinnedLength : ∀ source ∈ pinnedRows,
      source.length = n :=
    malTsevPrefixPinFoldProgram_row_length
      default operation anchor markers hlen
        rows hrows coordinate.val coordinate.isLt.le
  obtain ⟨witness, hsame, hpinned,
      hallowed⟩ :=
    malTsevConstraintCoordinateWitnessProgram_sound
      default operation
      (MalTsevPinnedPrefix relation
        anchor coordinate.val)
      (malTsevPinnedPrefix_preserves operation
        hmalTsev relation hpreserves anchor
          coordinate.val)
      pinnedRows hpinnedLength hpinnedFrame.subset
        indices allowed coordinate.val row hrow
  exact ⟨witness, hsame, hpinned.1, hallowed,
    by
      intro earlier hearier
      exact hpinned.2 earlier hearier⟩

/-- A printed pinned-prefix class contains a full witness for every
value connected to the anchor's value in the updated relation. The
pair and its common prefix may live at a different prefix; the
Mal'tsev transport moves the value to the anchor's prefix. -/
theorem malTsevConstraintPinnedClass_covers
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
            (List.ofFn tuple) ∈ allowed))
    (coordinate : Fin n)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor ∧
      malTsevProjectedKey default indices
        (List.ofFn anchor) ∈ allowed)
    (value : Fin d)
    (hconnected : CoPrefixAt
      (fun tuple : Fin n → Fin d =>
        relation tuple ∧
        malTsevProjectedKey default indices
          (List.ofFn tuple) ∈ allowed)
      coordinate (anchor coordinate) value) :
    let entries := (List.ofFn anchor).mapIdx
      fun index entry => (index, entry)
    let pinnedRows :=
      ((malTsevPrefixPinFoldProgram d default
        operation).run
          ((markers, rows),
            entries.take coordinate.val)).2
    let classRows :=
      (malTsevConstraintCoordinateWitnessProgram d
        indices.length default operation).run
          ((indices, allowed),
            (coordinate.val, pinnedRows))
    ∃ witness : Fin n → Fin d,
      List.ofFn witness ∈ classRows ∧
      relation witness ∧
      malTsevProjectedKey default indices
        (List.ofFn witness) ∈ allowed ∧
      witness coordinate = value ∧
      ∀ earlier : Fin n, earlier < coordinate →
        witness earlier = anchor earlier := by
  let entries := (List.ofFn anchor).mapIdx
    fun index entry => (index, entry)
  let pinnedRows :=
    ((malTsevPrefixPinFoldProgram d default
      operation).run
        ((markers, rows),
          entries.take coordinate.val)).2
  let classRows :=
    (malTsevConstraintCoordinateWitnessProgram d
      indices.length default operation).run
        ((indices, allowed),
          (coordinate.val, pinnedRows))
  let updated : (Fin n → Fin d) → Prop :=
    fun tuple => relation tuple ∧
      malTsevProjectedKey default indices
        (List.ofFn tuple) ∈ allowed
  obtain ⟨transported, htransported,
      htransportedValue, htransportedPrefix⟩ :=
    coPrefixAt_transport operation hmalTsev updated
      hupdatedPreserves coordinate
        (anchor coordinate) value anchor hanchor rfl
          hconnected
  have hpinned : MalTsevPinnedPrefix relation
      anchor coordinate.val transported := by
    exact ⟨htransported.1, by
      intro earlier hearier
      exact htransportedPrefix earlier
        (Fin.lt_def.mpr hearier)⟩
  have hpinnedFrame : MalTsevFrame
      (MalTsevPinnedPrefix relation
        anchor coordinate.val)
      (fun tuple => List.ofFn tuple ∈ pinnedRows) :=
    malTsevPrefixPinFoldProgram_isFrame default
      operation hmalTsev relation hpreserves
        anchor markers hlen rows hrows hframe
          coordinate.val coordinate.isLt.le
  have hpinnedLength : ∀ row ∈ pinnedRows,
      row.length = n :=
    malTsevPrefixPinFoldProgram_row_length
      default operation anchor markers hlen
        rows hrows coordinate.val coordinate.isLt.le
  have hcover :=
    malTsevConstraintCoordinateWitnessProgram_covers
      default operation hmalTsev
      (MalTsevPinnedPrefix relation
        anchor coordinate.val)
      (malTsevPinnedPrefix_preserves operation
        hmalTsev relation hpreserves anchor
          coordinate.val)
      pinnedRows hpinnedLength hpinnedFrame
      indices hindices allowed coordinate
        transported hpinned htransported.2
  obtain ⟨row, hrow, hkey⟩ :=
    List.mem_map.mp hcover
  obtain ⟨witness, hsame, hwitnessPinned,
      hwitnessAllowed⟩ :=
    malTsevConstraintCoordinateWitnessProgram_sound
      default operation
      (MalTsevPinnedPrefix relation
        anchor coordinate.val)
      (malTsevPinnedPrefix_preserves operation
        hmalTsev relation hpreserves anchor
          coordinate.val)
      pinnedRows hpinnedLength hpinnedFrame.subset
        indices allowed coordinate.val row hrow
  have hvalue : witness coordinate = value := by
    have hsameCoordinate :=
      projectedKey_extended_same_coordinate
        default indices coordinate
          witness transported
          (by simpa only [← hsame] using hkey)
    exact hsameCoordinate.trans htransportedValue
  refine ⟨witness, ?_, hwitnessPinned.1,
    ?_, hvalue, ?_⟩
  · exact hsame ▸ hrow
  · simpa only [hsame] using hwitnessAllowed
  · intro earlier hearier
    exact hwitnessPinned.2 earlier hearier

end SymPlGH.Complexity.Structured
