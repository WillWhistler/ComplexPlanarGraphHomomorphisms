module

public import SymPlGH.Complexity.Structured.MalTsevIndexedPinProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameCompressionSemantic

/-!
# Typed interpretation of complete printed frame rows

Physical algorithms carry lists of lists. Semantic frame theorems
use Fin-indexed assignments. On rows of declared arity, the
defaulted lookup interpretation is inverse to List.ofFn, so frame
membership and source-paid compression can be transported without
adding a choice oracle or copying any unprinted witness.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- A printed row as an `n`-tuple, padded with the default value. -/
def malTsevRowTuple {d : ℕ}
    (default : Fin d) (n : ℕ)
    (row : List (Fin d)) : Fin n → Fin d :=
  fun index => row[index.val]?.getD default

/-- The printed rows as `n`-tuples. -/
def malTsevTypedRows {d : ℕ}
    (default : Fin d) (n : ℕ)
    (rows : List (List (Fin d))) :
    List (Fin n → Fin d) :=
  rows.map (malTsevRowTuple default n)

/-- A row of length `n`, read as a tuple and listed again, is the original row. -/
theorem malTsevRowTuple_ofFn
    {d n : ℕ} (default : Fin d)
    (row : List (Fin d))
    (hlen : row.length = n) :
    List.ofFn (malTsevRowTuple default n row) = row := by
  apply List.ext_getElem
  · simp [hlen]
  · intro index hleft hright
    simp [malTsevRowTuple,
      List.getElem?_eq_getElem hright]

/-- Rows of length `n`, read as tuples and listed again, are the original rows. -/
theorem malTsevTypedRows_map_ofFn
    {d n : ℕ} (default : Fin d)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n) :
    (malTsevTypedRows default n rows).map
      List.ofFn = rows := by
  simp only [malTsevTypedRows, List.map_map]
  calc
    rows.map
        (List.ofFn ∘ malTsevRowTuple default n) =
      rows.map id := by
        apply List.map_congr_left
        intro row hrow
        exact malTsevRowTuple_ofFn default row
          (hrows row hrow)
    _ = rows := List.map_id rows

/-- For rows of length `n`, a tuple lies among the typed rows exactly when its list is one of the
    rows. -/
theorem mem_malTsevTypedRows_iff
    {d n : ℕ} (default : Fin d)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (tuple : Fin n → Fin d) :
    tuple ∈ malTsevTypedRows default n rows ↔
      List.ofFn tuple ∈ rows := by
  constructor
  · intro htuple
    have hmember : List.ofFn tuple ∈
        (malTsevTypedRows default n rows).map
          List.ofFn :=
      List.mem_map.mpr ⟨tuple, htuple, rfl⟩
    simpa only [malTsevTypedRows_map_ofFn
      default rows hrows] using hmember
  · intro htuple
    have hmember : List.ofFn tuple ∈
        (malTsevTypedRows default n rows).map
          List.ofFn := by
      simpa only [malTsevTypedRows_map_ofFn
        default rows hrows] using htuple
    obtain ⟨source, hsource, heq⟩ :=
      List.mem_map.mp hmember
    have hsame : tuple = source :=
      List.ofFn_injective heq.symm
    exact hsame ▸ hsource

/-- A frame given by list rows of length `n` is also a frame when the rows are read as tuples. -/
theorem malTsevFrame_typedRows
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows)) :
    MalTsevFrame relation
      (fun tuple => tuple ∈
        malTsevTypedRows default n rows) := by
  have hequiv : ∀ tuple : Fin n → Fin d,
      (tuple ∈ malTsevTypedRows default n rows) ↔
        List.ofFn tuple ∈ rows :=
    mem_malTsevTypedRows_iff default rows hrows
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    exact hframe.subset tuple
      ((hequiv tuple).1 htuple)
  · intro tuple htuple
    obtain ⟨witness, hwitness⟩ :=
      hframe.nonempty_of_nonempty tuple htuple
    exact ⟨witness,
      (hequiv witness).2 hwitness⟩
  · intro index first second hfirst hsecond hprefix
    obtain ⟨witnessFirst, witnessSecond,
      hwitnessFirst, hwitnessSecond, hfirstValue,
      hsecondValue, hshared⟩ :=
      hframe.commonPrefix index first second
        hfirst hsecond hprefix
    exact ⟨witnessFirst, witnessSecond,
      (hequiv witnessFirst).2 hwitnessFirst,
      (hequiv witnessSecond).2 hwitnessSecond,
      hfirstValue, hsecondValue, hshared⟩

/-- A semantic frame for a physically printed full-row list can be
presented to the typed normalizer without changing its
physical input. -/
theorem malTsevCompressedFrameProgram_isFrame_onRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n) :
    MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈
        (malTsevCompressedFrameProgram d
          operation).run (markers, rows)) := by
  let typed := malTsevTypedRows default n rows
  have htyped : MalTsevFrame relation
      (fun tuple => tuple ∈ typed) :=
    malTsevFrame_typedRows default relation rows
      hrows hframe
  have hresult :=
    malTsevCompressedFrameProgram_isFrame
      operation hmalTsev relation hpreserves
        typed htyped markers hlen hn
  dsimp only [typed] at hresult
  rw [malTsevTypedRows_map_ofFn default
    rows hrows] at hresult
  exact hresult

/-- For a Mal'tsev operation, the indexed pin applied to a frame of list rows gives a frame of the
    relation with the coordinate pinned. -/
theorem malTsevIndexedPinProgram_isFrame_onRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (markers : List Unit) (hlen : markers.length = n)
    (pinIndex : Fin n) (value : Fin d)
    (hconstant : ∀ first second,
      relation first → relation second →
      ∀ j : Fin n, j.val < pinIndex.val →
        first j = second j) :
    MalTsevFrame
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      (fun tuple => List.ofFn tuple ∈
        (malTsevIndexedPinProgram d default
          operation).run
            ((pinIndex.val, value),
              (markers, rows))) := by
  let typed := malTsevTypedRows default n rows
  have htyped : MalTsevFrame relation
      (fun tuple => tuple ∈ typed) :=
    malTsevFrame_typedRows default relation rows
      hrows hframe
  have hresult :=
    malTsevIndexedPinProgram_isFrame default
      operation hmalTsev relation hpreserves
        typed htyped markers hlen pinIndex
          value hconstant
  dsimp only [typed] at hresult
  rw [malTsevTypedRows_map_ofFn default
    rows hrows] at hresult
  exact hresult

/-- Every row printed by the indexed pin program has length the number of markers. -/
theorem malTsevIndexedPinProgram_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (markers : List Unit)
    (pinIndex : Fin n) (value : Fin d)
    (row : List (Fin d))
    (hrow : row ∈
      (malTsevIndexedPinProgram d default
        operation).run
          ((pinIndex.val, value),
            (markers, rows))) :
    row.length = n := by
  rw [malTsevIndexedPinProgram_run] at hrow
  let available :=
    malTsevIndexedPinAvailableRows default
      operation pinIndex.val value rows markers
  have htyped : MalTsevFrame relation
      (fun tuple => tuple ∈
        malTsevTypedRows default n rows) :=
    malTsevFrame_typedRows default relation rows
      hrows hframe
  have havailable : ∀ source ∈ available,
      source.length = n := by
    intro source hsource
    have hsourceTyped : source ∈
        malTsevIndexedPinAvailableRows default
          operation pinIndex.val value
          ((malTsevTypedRows default n rows).map
            List.ofFn) markers := by
      simpa only [malTsevTypedRows_map_ofFn
        default rows hrows] using hsource
    obtain ⟨tuple, rfl, _, _⟩ :=
      malTsevIndexedPinAvailableRows_sound
        default operation relation hpreserves
        (malTsevTypedRows default n rows)
        htyped.subset markers pinIndex value
          source hsourceTyped
    simp
  have hseed : ∀ source ∈ rows ++ available,
      source.length = n := by
    intro source hsource
    rcases List.mem_append.mp hsource with
      hleft | hright
    · exact hrows source hleft
    · exact havailable source hright
  have hround : row ∈
      malTsevProjectedWitnessRound default operation
        (malTsevMarkerIndices markers)
          (rows ++ available) :=
    malTsevFilterProjectedWitnesses_subset
      default [pinIndex.val] [[value]] _ row hrow
  exact projectedWitnessRound_row_length default
    operation (malTsevMarkerIndices markers)
      (rows ++ available) hseed row hround

end SymPlGH.Complexity.Structured
