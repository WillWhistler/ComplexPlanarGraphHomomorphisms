module

public import SymPlGH.Complexity.Structured.MalTsevFrameCompressionSemantic
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Encoding.FinListUniformSize

/-!
# A small physical frame at every arity

The normalized query rows give a frame at positive arity. Retaining
the input frame's first row also supplies a base witness at arity zero.
The resulting physical list has at most `1 + n*d` full rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevFrameCompressionTotal.F (d : ℕ) := finBitEncoding d
open MalTsevFrameCompressionTotal
abbrev MalTsevFrameCompressionTotal.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevFrameCompressionTotal.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevFrameCompressionTotal.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevFrameCompressionTotal.Input (d : ℕ) :=
  prodBitEncoding Markers (Rows d)

/-- Keep the optional base row, followed by all full-length
normalized query rows. -/
def malTsevTotalCompressedFrameRows
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    List (List (Fin d)) :=
  frames.head?.toList ++
    malTsevCompressedFrameRows d operation markers frames

/-- The normalized short-table printer, physical length filter and
optional base selection form one standard-TM2 program. -/
noncomputable def malTsevTotalCompressedFrameProgram
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List Unit × List (List (Fin d)))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let In := Input d
  let R := Row d
  let Rs := Rows d
  let frames : Program _ (List (List (Fin d))) In Rs :=
    projectSecond Markers Rs
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let baseOption : Program _ (Option (List (Fin d)))
      In (optionBitEncoding R) :=
    (selectOptionalFramedList R).comp
      (zero.fanout frames)
  let baseValue : Program _ (List (Fin d)) In R :=
    (optionGetD R []).comp baseOption
  let baseSingleton : Program _ (List (List (Fin d)))
      In Rs :=
    (singletonFramedList R).comp baseValue
  let basePresent : Program _ Bool In boolBitEncoding :=
    (optionIsSome R).comp baseOption
  let noBase : Program _ (List (List (Fin d))) In Rs :=
    constant In Rs []
  let baseRows : Program _ (List (List (Fin d)))
      In Rs :=
    (selectByBool Rs).comp
      (basePresent.fanout
        (baseSingleton.fanout noBase))
  exact (appendFramedList R).comp
    (baseRows.fanout
      (malTsevCompressedFrameProgram d operation))

/-- The program computes the total compressed frame rows, valid at every arity. -/
@[simp] theorem malTsevTotalCompressedFrameProgram_run
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    (malTsevTotalCompressedFrameProgram d operation).run
      (markers, frames) =
        malTsevTotalCompressedFrameRows d operation
          markers frames := by
  cases frames with
  | nil =>
      simp [malTsevTotalCompressedFrameProgram,
        malTsevTotalCompressedFrameRows]
  | cons first rest =>
      simp [malTsevTotalCompressedFrameProgram,
        malTsevTotalCompressedFrameRows]

/-- The physical row count is bounded on every input. -/
theorem malTsevTotalCompressedFrameRows_card_le
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    (malTsevTotalCompressedFrameRows d operation
      markers frames).length ≤
        1 + markers.length * d := by
  have hbase : frames.head?.toList.length ≤ 1 := by
    cases frames <;> simp
  have hquery := malTsevCompressedFrameRows_card_le
    d operation markers frames
  simp only [malTsevTotalCompressedFrameRows,
    List.length_append]
  omega

/-- The checked program prints no more than one base row and one
row per coordinate/domain-value key. -/
theorem malTsevTotalCompressedFrameProgram_card_le
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    ((malTsevTotalCompressedFrameProgram d operation).run
      (markers, frames)).length ≤
        1 + markers.length * d := by
  rw [malTsevTotalCompressedFrameProgram_run]
  exact malTsevTotalCompressedFrameRows_card_le
    d operation markers frames

/-- All selected rows are full-length whenever the supplied frame
rows are full-length. The nullary base row has length zero. -/
theorem malTsevTotalCompressedFrameRows_row_length
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d)))
    (hframes : ∀ row ∈ frames,
      row.length = markers.length)
    (row : List (Fin d))
    (hrow : row ∈ malTsevTotalCompressedFrameRows
      d operation markers frames) :
    row.length = markers.length := by
  rcases List.mem_append.mp hrow with hbase | hquery
  · have hmem : row ∈ frames := by
      cases frames with
      | nil => simp at hbase
      | cons first rest =>
          simp only [List.head?_cons,
            Option.toList_some,
            List.mem_singleton] at hbase
          subst row
          simp
    exact hframes row hmem
  · exact malTsevCompressedFrameRows_row_length
      d operation markers frames row hquery

/-- Canonical typed input rows yield only full-length physical
output rows, ready for the next adjacent-swap frame step. -/
theorem malTsevTotalCompressedFrameProgram_row_length
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (markers : List Unit)
    (hlen : markers.length = n) :
    ∀ row ∈
      (malTsevTotalCompressedFrameProgram d operation).run
        (markers, frames.map List.ofFn),
      row.length = n := by
  intro row hrow
  have hinput : ∀ inputRow ∈ frames.map List.ofFn,
      inputRow.length = markers.length := by
    intro inputRow hinputRow
    obtain ⟨tuple, _, rfl⟩ :=
      List.mem_map.mp hinputRow
    simp [hlen]
  have hselected := malTsevTotalCompressedFrameRows_row_length
    d operation markers (frames.map List.ofFn)
      hinput row
  exact (hselected (by simpa only
    [malTsevTotalCompressedFrameProgram_run]
    using hrow)).trans hlen

/-- The optional base and kept query rows are exactly the image of
the deterministic normalized witness table. This includes arity zero. -/
theorem malTsevTotalCompressedFrameProgram_isFrame
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (markers : List Unit)
    (hlen : markers.length = n) :
    MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈
        (malTsevTotalCompressedFrameProgram d operation).run
          (markers, frames.map List.ofFn)) := by
  rw [malTsevTotalCompressedFrameProgram_run]
  let table := MalTsevFrame.toPrintedWitnessTable
    operation hmalTsev relation hpreserves frames hframe
  have hbase (tuple : Fin n → Fin d) :
      List.ofFn tuple ∈
        (frames.map List.ofFn).head?.toList ↔
        table.base = some tuple := by
    change List.ofFn tuple ∈
      (frames.map List.ofFn).head?.toList ↔
        frames.head? = some tuple
    cases frames with
    | nil => simp
    | cons first rest =>
        simp only [List.map_cons, List.head?_cons,
          Option.toList_some, List.mem_singleton]
        constructor
        · intro heq
          exact congrArg some (List.ofFn_injective heq.symm)
        · intro heq
          exact congrArg List.ofFn (Option.some.inj heq.symm)
  have hmember (tuple : Fin n → Fin d) :
      List.ofFn tuple ∈
        malTsevTotalCompressedFrameRows d operation
          markers (frames.map List.ofFn) ↔
        table.frame tuple := by
    rw [malTsevTotalCompressedFrameRows,
      List.mem_append]
    change _ ↔ table.base = some tuple ∨
      ∃ index : Fin n, ∃ value : Fin d,
        table.query index value = some tuple
    rw [hbase tuple]
    exact or_congr Iff.rfl
      (mem_malTsevCompressedFrameRows_iff_query
        operation frames markers hlen tuple)
  have hsmall : MalTsevFrame relation table.frame :=
    table.is_frame
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    exact hsmall.subset tuple ((hmember tuple).mp htuple)
  · intro tuple htuple
    obtain ⟨witness, hwitness⟩ :=
      hsmall.nonempty_of_nonempty tuple htuple
    exact ⟨witness, (hmember witness).mpr hwitness⟩
  · intro index first second hfirst hsecond hprefix
    obtain ⟨witnessFirst, witnessSecond,
      hmemberFirst, hmemberSecond,
      hvalueFirst, hvalueSecond, hshared⟩ :=
      hsmall.commonPrefix index first second
        hfirst hsecond hprefix
    exact ⟨witnessFirst, witnessSecond,
      (hmember witnessFirst).mpr hmemberFirst,
      (hmember witnessSecond).mpr hmemberSecond,
      hvalueFirst, hvalueSecond, hshared⟩

/-- At canonical arity, the entire framed output has an explicit
quadratic bound in the marker count for each fixed domain. -/
theorem malTsevTotalCompressedFrameProgram_word_size_le
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (markers : List Unit)
    (hlen : markers.length = n) :
    (Rows d).size
      ((malTsevTotalCompressedFrameProgram d operation).run
        (markers, frames.map List.ofFn)) ≤
      2 * ((1 + n * d) *
        (2 * (n * (finBitEncodingUniformBound d + 1) + 1)
          + 1) + 1) := by
  let output :=
    (malTsevTotalCompressedFrameProgram d operation).run
      (markers, frames.map List.ofFn)
  have hcount : output.length ≤ 1 + n * d := by
    simpa only [output, hlen] using
      malTsevTotalCompressedFrameProgram_card_le
        d operation markers (frames.map List.ofFn)
  have hrow : ∀ row ∈ output,
      row.length = n := by
    exact malTsevTotalCompressedFrameProgram_row_length
      operation frames markers hlen
  have hsingle : ∀ row ∈ output,
      (Row d).size row ≤
        2 * (n * (finBitEncodingUniformBound d + 1) + 1) := by
    intro row hmember
    calc
      (Row d).size row ≤
          2 * (row.length *
            (finBitEncodingUniformBound d + 1) + 1) :=
        finListBitEncoding_size_le_uniformBound d row
      _ = _ := by rw [hrow row hmember]
  calc
    (Rows d).size output ≤
        2 * (output.length *
          (2 * (n * (finBitEncodingUniformBound d + 1) + 1)
            + 1) + 1) :=
      listBitEncoding_size_le (Row d) output _ hsingle
    _ ≤ _ := by gcongr

end SymPlGH.Complexity.Structured
