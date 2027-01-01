module

public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Finite

/-!
# Costed positional natural remainders

A target exponent row and a candidate left-allocation row are
physically framed binary-natural lists. The remainder machine takes
coordinatewise truncated differences. The validity machine checks
equal row lengths and rejects every coordinate at which the candidate
exceeds the target.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Total semantics for positional truncated subtraction; a missing
candidate coordinate defaults to zero. -/
def positionalNaturalRemainder
    (target candidate : List ℕ) : List ℕ :=
  target.mapIdx fun i value => value - candidate[i]?.getD 0

/-- The positional remainder has the length of the target row. -/
@[simp] theorem positionalNaturalRemainder_length
    (target candidate : List ℕ) :
    (positionalNaturalRemainder target candidate).length =
      target.length := by
  simp [positionalNaturalRemainder]

/-- Entry `i` of the positional remainder is the truncated difference of the target and candidate
    entries, a missing candidate entry counting as zero. -/
theorem positionalNaturalRemainder_getElem
    (target candidate : List ℕ) (i : ℕ)
    (hi : i < target.length) :
    (positionalNaturalRemainder target candidate)[i]'(by simpa using hi) =
      target[i]'hi - candidate[i]?.getD 0 := by
  simp [positionalNaturalRemainder,
    List.getElem_mapIdx]

/-- Standard TM2 positional remainder writer. -/
noncomputable def positionalNaturalRemainderProgram :
    Program (List ℕ × List ℕ) (List ℕ)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding))
      (listBitEncoding natBitEncoding) :=
  ((mapFramedList subtract).comp
    (zipFramedListsWithDefault natBitEncoding natBitEncoding 0)).transport
      (fun input => positionalNaturalRemainder input.1 input.2)
      (by
        rintro ⟨target, candidate⟩
        simp [positionalNaturalRemainder,
          List.mapIdx_eq_ofFn, Function.comp_def])

/-- The program computes the positional remainder. -/
@[simp] theorem positionalNaturalRemainderProgram_run
    (target candidate : List ℕ) :
    positionalNaturalRemainderProgram.run (target, candidate) =
      positionalNaturalRemainder target candidate := rfl

/-- The offending positional pairs, with a missing candidate defaulting
to zero. -/
def positionalNaturalViolations
    (target candidate : List ℕ) : List (ℕ × ℕ) :=
  (target.mapIdx fun i value =>
    (value, candidate[i]?.getD 0)).filter
      (fun pair => decide (pair.1 < pair.2))

/-- A total, physically checked validity condition. -/
def positionalNaturalWithin
    (target candidate : List ℕ) : Bool :=
  decide (target.length = candidate.length) &&
    decide ((positionalNaturalViolations target candidate).length = 0)

/-- Standard TM2 validity test for a candidate coordinate row. -/
noncomputable def positionalNaturalWithinProgram :
    Program (List ℕ × List ℕ) Bool
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding))
      boolBitEncoding := by
  let N := natBitEncoding
  let L := listBitEncoding N
  let I := prodBitEncoding L L
  let pair := prodBitEncoding N N
  let target := projectFirst L L
  let candidate := projectSecond L L
  let zipped := zipFramedListsWithDefault N N 0
  let violations := (filterFramedList lessThan).comp zipped
  let violationCount :=
    (lengthFramedList pair).comp violations
  let zero := constant I N 0
  let noViolations := equal.comp (violationCount.fanout zero)
  let lengths := equal.comp
    (((lengthFramedList N).comp target).fanout
      ((lengthFramedList N).comp candidate))
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)
  exact (both.comp (lengths.fanout noViolations)).transport
    (fun input => positionalNaturalWithin input.1 input.2)
    (by
      rintro ⟨targetValues, candidateValues⟩
      simp [positionalNaturalWithin,
        positionalNaturalViolations, both, lengths,
        noViolations, violationCount, violations,
        zipped, target, candidate, zero,
        lessThan_run])

/-- The program computes the positional containment test. -/
@[simp] theorem positionalNaturalWithinProgram_run
    (target candidate : List ℕ) :
    positionalNaturalWithinProgram.run (target, candidate) =
      positionalNaturalWithin target candidate := rfl

/-- The validity bit means exactly that rows have equal lengths and
the candidate is coordinatewise at most the target. -/
theorem positionalNaturalWithin_eq_true_iff
    (target candidate : List ℕ) :
    positionalNaturalWithin target candidate = true ↔
      target.length = candidate.length ∧
        ∀ i : Fin target.length,
          candidate[i.val]?.getD 0 ≤ target[i.val] := by
  constructor
  · intro h
    simp only [positionalNaturalWithin, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨hlength, hzero⟩
    refine ⟨hlength, ?_⟩
    have hnil : positionalNaturalViolations target candidate = [] :=
      List.length_eq_zero_iff.mp hzero
    have hclean := List.filter_eq_nil_iff.mp hnil
    intro i
    have hmem :
        (target[i.val], candidate[i.val]?.getD 0) ∈
          target.mapIdx (fun index value =>
            (value, candidate[index]?.getD 0)) :=
      List.mem_mapIdx.mpr ⟨i.val, i.isLt, rfl⟩
    have hnot := hclean _ hmem
    simpa only [decide_eq_true_eq, not_lt] using hnot
  · rintro ⟨hlength, hcoordinate⟩
    have hnil : positionalNaturalViolations target candidate = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro pair hmem
      rcases List.mem_mapIdx.mp hmem with ⟨index, hindex, rfl⟩
      have hle := hcoordinate ⟨index, hindex⟩
      simpa only [decide_eq_true_eq, not_lt] using hle
    simp [positionalNaturalWithin, hlength, hnil]

end SymPlGH.Complexity.Structured
