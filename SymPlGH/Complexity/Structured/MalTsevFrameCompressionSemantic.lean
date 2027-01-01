module

public import SymPlGH.Complexity.Structured.MalTsevFrameCompressionProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableSemantic

/-!
# Correctness of source-paid small-frame compression

For positive arity, the normalized short-table row is full length
exactly when its typed query is present. Filtering those rows gives
a small common-prefix frame, with at most n*d full rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

private theorem normalizedQuery_row_iff
    {d n : ℕ} (hd : 0 < d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (index : Fin n) (value : Fin d)
    (tuple : Fin n → Fin d) :
    malTsevFrameNormalizedQuery operation frames
      index value = some tuple ↔
    malTsevFrameNormalizedRow ⟨0, hd⟩ operation
      (malTsevFrameCoPrefixRecords n
        (frames.map List.ofFn))
      (index.val, value) = List.ofFn tuple := by
  constructor
  · intro hquery
    unfold malTsevFrameNormalizedQuery at hquery
    simp only [dite_eq_left hd] at hquery
    split_ifs at hquery with hlen
    · have hentry := Option.some.inj hquery
      calc
        _ = List.ofFn
            (SymPlGH.Encoding.Table.entry
              (malTsevFrameNormalizedRow ⟨0, hd⟩
                operation
                (malTsevFrameCoPrefixRecords n
                  (frames.map List.ofFn))
                (index.val, value))
              hlen) :=
            (SymPlGH.Encoding.Table.ofFn_entry
              _ hlen).symm
        _ = List.ofFn tuple :=
          congrArg List.ofFn hentry
  · intro hrow
    unfold malTsevFrameNormalizedQuery
    simp only [dite_eq_left hd]
    rw [hrow]
    simp only [List.length_ofFn]
    simp only [dite_eq_left trivial]
    congr 1
    funext slot
    simp [SymPlGH.Encoding.Table.entry]

/-- For positive arity, the kept full rows are precisely the
successful deterministic normalized queries. -/
theorem mem_malTsevCompressedFrameRows_iff_query
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (markers : List Unit) (hlen : markers.length = n)
    (tuple : Fin n → Fin d) :
    List.ofFn tuple ∈
      malTsevCompressedFrameRows d operation
        markers (frames.map List.ofFn) ↔
      ∃ index : Fin n, ∃ value : Fin d,
        malTsevFrameNormalizedQuery operation
          frames index value = some tuple := by
  constructor
  · intro hmember
    have hrow : List.ofFn tuple ∈
        (malTsevFrameNormalizedShortTable d operation
          markers (frames.map List.ofFn)).1.2 :=
      (List.mem_filter.mp hmember).1
    change List.ofFn tuple ∈
      (allMalTsevWitnessKeys markers.length d).map
        (fun key =>
          if hd : 0 < d then
            malTsevFrameNormalizedRow ⟨0, hd⟩
              operation
              (malTsevFrameCoPrefixRecords
                markers.length (frames.map List.ofFn))
              key
          else []) at hrow
    obtain ⟨key, hkey, heq⟩ :=
      List.mem_map.mp hrow
    rcases key with ⟨rawIndex, value⟩
    have hraw : rawIndex < n := by
      rw [hlen] at hkey
      obtain ⟨index, _, hentry⟩ :=
        List.mem_flatMap.mp hkey
      obtain ⟨entry, _, hpair⟩ :=
        List.mem_map.mp hentry
      have heqIndex : rawIndex = index.val :=
        (congrArg Prod.fst hpair).symm
      simpa only [heqIndex] using index.isLt
    let index : Fin n := ⟨rawIndex, hraw⟩
    have hd : 0 < d :=
      Nat.zero_lt_of_lt value.isLt
    have hnormalized :
        malTsevFrameNormalizedRow ⟨0, hd⟩
          operation
          (malTsevFrameCoPrefixRecords n
            (frames.map List.ofFn))
          (index.val, value) = List.ofFn tuple := by
      simpa [index, hlen, hd] using heq
    exact ⟨index, value,
      (normalizedQuery_row_iff hd operation
        frames index value tuple).2 hnormalized⟩
  · rintro ⟨index, value, hquery⟩
    have hd : 0 < d :=
      Nat.zero_lt_of_lt value.isLt
    have hrow :=
      (normalizedQuery_row_iff hd operation
        frames index value tuple).1 hquery
    apply List.mem_filter.mpr
    refine ⟨?_, by simp [hlen]⟩
    change List.ofFn tuple ∈
      (allMalTsevWitnessKeys markers.length d).map
        (fun key =>
          if hd : 0 < d then
            malTsevFrameNormalizedRow ⟨0, hd⟩
              operation
              (malTsevFrameCoPrefixRecords
                markers.length (frames.map List.ofFn))
              key
          else [])
    apply List.mem_map.mpr
    refine ⟨(index.val, value), ?_, ?_⟩
    · rw [hlen]
      simp [allMalTsevWitnessKeys,
        List.mem_flatMap]
    · simpa [hlen, hd] using hrow

/-- The physically kept full rows form a common-prefix frame.
The filtered list has at most n*d rows, so this can be used after
each pin to prevent degree growth in a prefix iteration. -/
theorem malTsevCompressedFrameProgram_isFrame
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n) :
    MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈
        (malTsevCompressedFrameProgram d operation).run
          (markers, frames.map List.ofFn)) := by
  rw [malTsevCompressedFrameProgram_run]
  let table := MalTsevFrame.toPrintedWitnessTable
    operation hmalTsev relation hpreserves
      frames hframe
  have hqueryMem : ∀ (index : Fin n)
      (value : Fin d) (witness : Fin n → Fin d),
      table.query index value = some witness →
      List.ofFn witness ∈
        malTsevCompressedFrameRows d operation
          markers (frames.map List.ofFn) := by
    intro index value witness hquery
    exact (mem_malTsevCompressedFrameRows_iff_query
      operation frames markers hlen witness).2
        ⟨index, value, hquery⟩
  refine ⟨?_, ?_, ?_⟩
  · intro tuple hmember
    obtain ⟨index, value, hquery⟩ :=
      (mem_malTsevCompressedFrameRows_iff_query
        operation frames markers hlen tuple).1
          hmember
    exact (table.sound index value tuple hquery).1
  · intro tuple htuple
    let index : Fin n := ⟨0, hn⟩
    obtain ⟨witness, hquery⟩ :=
      table.complete index tuple htuple
    exact ⟨witness,
      hqueryMem index (tuple index) witness hquery⟩
  · intro index first second hfirst hsecond
      hprefix
    obtain ⟨witnessFirst, hqueryFirst⟩ :=
      table.complete index first hfirst
    obtain ⟨witnessSecond, hquerySecond⟩ :=
      table.complete index second hsecond
    refine ⟨witnessFirst, witnessSecond,
      hqueryMem index (first index) witnessFirst
        hqueryFirst,
      hqueryMem index (second index) witnessSecond
        hquerySecond,
      (table.sound index (first index)
        witnessFirst hqueryFirst).2,
      (table.sound index (second index)
        witnessSecond hquerySecond).2, ?_⟩
    exact table.commonPrefix index
      (first index) (second index)
      witnessFirst witnessSecond
      hqueryFirst hquerySecond
      ⟨first, second, hfirst, hsecond,
        rfl, rfl, hprefix⟩

end SymPlGH.Complexity.Structured
