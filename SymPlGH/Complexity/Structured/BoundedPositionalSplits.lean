module

public import SymPlGH.Complexity.Structured.PositionalNaturalRemainder
public import SymPlGH.Complexity.Structured.FixedCountVectorGrid
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Source-paid candidate splits of a positional exponent row

For a fixed coordinate dimension, the unary-bound grid
prints every candidate left row. Costed positional comparison removes
overshooting candidates; subtraction prints the right remainder.
The retained-row, filter, map, and dedup machines yield one standard
TM2 program for the distinct valid split pairs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Fixed-dimensional standard TM2 enumerator of distinct valid
left/right positional splits. The changing bound is unary-encoded. -/
noncomputable def boundedPositionalSplitsProgram
    (dimension : ℕ) :
    Program (List ℕ × ℕ) (List (List ℕ × List ℕ))
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (listBitEncoding
        (prodBitEncoding (listBitEncoding natBitEncoding)
          (listBitEncoding natBitEncoding))) := by
  let N := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let S := prodBitEncoding N N
  let T := prodBitEncoding boolBitEncoding S
  let I := prodBitEncoding N U
  let target : Program (List ℕ × ℕ) (List ℕ) I N :=
    projectFirst N U
  let bound : Program (List ℕ × ℕ) ℕ I U :=
    projectSecond N U
  let grid := (fixedCountVectorGrid dimension).comp bound
  let candidate : Program (List ℕ × List ℕ) (List ℕ) S N :=
    projectSecond N N
  let split := candidate.fanout positionalNaturalRemainderProgram
  let checked := positionalNaturalWithinProgram.fanout split
  let rows := (retainedWordRow checked).comp
    (target.fanout grid)
  let accepted := (filterFramedList
    (projectFirst boolBitEncoding S)).comp rows
  let pairs := (mapFramedList
    (projectSecond boolBitEncoding S)).comp accepted
  exact (dedupFramedList S).comp pairs

/-- The machine's result is the deduplicated list of valid candidate
rows paired with their coordinatewise remainders. -/
theorem boundedPositionalSplitsProgram_run
    (dimension : ℕ) (target : List ℕ) (bound : ℕ) :
    (boundedPositionalSplitsProgram dimension).run
        (target, bound) =
      (dedupFramedList
        (prodBitEncoding (listBitEncoding natBitEncoding)
          (listBitEncoding natBitEncoding))).run
        (((((fixedCountVectorGrid dimension).run bound).map
          (fun candidate =>
            (positionalNaturalWithin target candidate,
              (candidate,
                positionalNaturalRemainder target candidate)))).filter
          (fun tagged => tagged.1)).map (fun tagged => tagged.2)) := by
  unfold boundedPositionalSplitsProgram
  simp only [Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    retainedWordRow_run, filterFramedList_run,
    mapFramedList_run,
    positionalNaturalWithinProgram_run,
    positionalNaturalRemainderProgram_run]
  rfl

/-- Exact set-level characterization of every emitted split. No
candidate is accepted unless its positional comparison passed. -/
theorem mem_boundedPositionalSplitsProgram_run_iff
    (dimension : ℕ) (target : List ℕ) (bound : ℕ)
    (pair : List ℕ × List ℕ) :
    pair ∈ (boundedPositionalSplitsProgram dimension).run
        (target, bound) ↔
      ∃ candidate ∈ (fixedCountVectorGrid dimension).run bound,
        positionalNaturalWithin target candidate = true ∧
          pair = (candidate,
            positionalNaturalRemainder target candidate) := by
  rw [boundedPositionalSplitsProgram_run,
    mem_dedupFramedList_run]
  constructor
  · intro h
    obtain ⟨tagged, htagged, heq⟩ := List.mem_map.mp h
    obtain ⟨hmapped, hvalid⟩ := List.mem_filter.mp htagged
    obtain ⟨candidate, hcandidate, htag⟩ := List.mem_map.mp hmapped
    subst tagged
    exact ⟨candidate, hcandidate, hvalid, heq.symm⟩
  · rintro ⟨candidate, hcandidate, hvalid, rfl⟩
    apply List.mem_map.mpr
    refine ⟨(positionalNaturalWithin target candidate,
      (candidate, positionalNaturalRemainder target candidate)), ?_, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_, hvalid⟩
    exact List.mem_map.mpr ⟨candidate, hcandidate, rfl⟩

/-- Deduplication makes the emitted split row list suitable for a
commutative field sum without multiplicity correction. -/
theorem boundedPositionalSplitsProgram_nodup
    (dimension : ℕ) (target : List ℕ) (bound : ℕ) :
    ((boundedPositionalSplitsProgram dimension).run
      (target, bound)).Nodup := by
  rw [boundedPositionalSplitsProgram_run]
  exact dedupFramedList_run_nodup _ _

end SymPlGH.Complexity.Structured
