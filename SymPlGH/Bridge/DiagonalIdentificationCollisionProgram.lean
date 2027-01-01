module

public import SymPlGH.Bridge.DiagonalIdentificationFiniteSurjection
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid search for a repeated coordinate

The public occurrence row itself pays for the Cartesian candidate list.
Every candidate records two physical positions and their labels. The
first matching candidate is selected with a framed-list machine; no
unbounded numeric search is hidden in the output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev DiagonalIdentificationCollisionProgram.N := natBitEncoding
open DiagonalIdentificationCollisionProgram
abbrev DiagonalIdentificationCollisionProgram.Row := listBitEncoding N
abbrev DiagonalIdentificationCollisionProgram.Entry := prodBitEncoding N N
abbrev DiagonalIdentificationCollisionProgram.Candidate := prodBitEncoding Entry Entry

/-- A pair of physical occurrences with different positions and the
same variable label. -/
def numericCollision (pair : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (pair.1.1 ≠ pair.2.1 ∧ pair.1.2 = pair.2.2)

/-- A standard TM2 Boolean test on a pair of numbered scope entries. -/
noncomputable def numericCollisionPredicate :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      Candidate boolBitEncoding := by
  let first : Program _ (ℕ × ℕ) Candidate Entry :=
    projectFirst Entry Entry
  let second : Program _ (ℕ × ℕ) Candidate Entry :=
    projectSecond Entry Entry
  let firstPosition := (projectFirst N N).comp first
  let secondPosition := (projectFirst N N).comp second
  let firstLabel := (projectSecond N N).comp first
  let secondLabel := (projectSecond N N).comp second
  let positionsEqual := equal.comp
    (firstPosition.fanout secondPosition)
  let labelsEqual := equal.comp
    (firstLabel.fanout secondLabel)
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun bits : Bool × Bool => !bits.1 && bits.2)
  exact (both.comp (positionsEqual.fanout labelsEqual)).transport
    numericCollision (by
      rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩
      by_cases hij : i = j <;> by_cases hab : a = b <;>
        simp [numericCollision, positionsEqual, labelsEqual,
          firstPosition, secondPosition, firstLabel, secondLabel,
          first, second, both, hij, hab])

/-- The collision predicate program computes the collision test. -/
@[simp] theorem numericCollisionPredicate_run
    (pair : (ℕ × ℕ) × (ℕ × ℕ)) :
    numericCollisionPredicate.run pair = numericCollision pair := rfl

/-- All ordered pairs of actual public occurrence positions. -/
noncomputable def numericCollisionCandidates :
    Program (List ℕ) (List ((ℕ × ℕ) × (ℕ × ℕ)))
      Row (listBitEncoding Candidate) :=
  (cartesianFramedList Entry Entry).comp
    ((enumerateFramedList N).fanout (enumerateFramedList N))

/-- The candidates program lists the ordered pairs of indexed entries. -/
@[simp] theorem numericCollisionCandidates_run (row : List ℕ) :
    numericCollisionCandidates.run row =
      (row.mapIdx fun i a => (i, a)).flatMap fun first =>
        (row.mapIdx fun j b => (j, b)).map fun second =>
          (first, second) := by
  simp [numericCollisionCandidates]

/-- The first duplicate pair, retaining the two labels as a
certificate for the numeric comparison. -/
noncomputable def numericFirstCollisionProgram :
    Program (List ℕ) (Option ((ℕ × ℕ) × (ℕ × ℕ)))
      Row (optionBitEncoding Candidate) :=
  ((selectOptionalFramedList Candidate).comp
    ((constant (listBitEncoding Candidate) N 0).fanout
      (Program.identity (listBitEncoding Candidate)))).comp
        ((filterFramedList numericCollisionPredicate).comp
          numericCollisionCandidates)

/-- The first collision program finds the first colliding pair. -/
@[simp] theorem numericFirstCollisionProgram_run (row : List ℕ) :
    numericFirstCollisionProgram.run row =
      (((row.mapIdx fun i a => (i, a)).flatMap fun first =>
        (row.mapIdx fun j b => (j, b)).map fun second =>
          (first, second)).filter numericCollision)[0]? := by
  have hpred : numericCollisionPredicate.run = numericCollision := by
    funext pair
    exact numericCollisionPredicate_run pair
  simp [numericFirstCollisionProgram, hpred]

/-- A selected candidate is an actual equal-label pair at two
different public positions. -/
theorem numericFirstCollisionProgram_sound
    (row : List ℕ) (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : numericFirstCollisionProgram.run row = some pair) :
    pair.1.1 < row.length ∧ pair.2.1 < row.length ∧
      pair.1.1 ≠ pair.2.1 ∧
        pair.1.2 = pair.2.2 ∧
          row[pair.1.1]? = some pair.1.2 ∧
            row[pair.2.1]? = some pair.2.2 := by
  rw [numericFirstCollisionProgram_run] at hpair
  have hmem : pair ∈
      (((row.mapIdx fun i a => (i, a)).flatMap fun first =>
        (row.mapIdx fun j b => (j, b)).map fun second =>
          (first, second)).filter numericCollision) :=
    List.mem_of_getElem? hpair
  obtain ⟨hcandidates, hcollision⟩ :=
    List.mem_filter.mp hmem
  obtain ⟨first, hfirst, hsecond⟩ :=
    List.mem_flatMap.mp hcandidates
  obtain ⟨second, hsecondMem, hpairEq⟩ :=
    List.mem_map.mp hsecond
  obtain ⟨i, hi, hfirstEq⟩ := List.mem_mapIdx.mp hfirst
  obtain ⟨j, hj, hsecondEq⟩ := List.mem_mapIdx.mp hsecondMem
  subst first
  subst second
  subst pair
  have hnumeric : i ≠ j ∧ row[i] = row[j] := by
    simpa [numericCollision] using
      (of_decide_eq_true hcollision)
  exact ⟨hi, hj, hnumeric.1, hnumeric.2,
    by simp [hi], by simp [hj]⟩

/-- A duplicate in the physical row guarantees that the standard
TM2 search returns one. -/
theorem numericFirstCollisionProgram_exists
    (row : List ℕ)
    (hexists : ∃ i j : Fin row.length,
      i ≠ j ∧ row.get i = row.get j) :
    ∃ pair, numericFirstCollisionProgram.run row = some pair := by
  obtain ⟨i, j, hne, heq⟩ := hexists
  have hi := i.isLt
  have hj := j.isLt
  have hneVal : i.val ≠ j.val := by
    intro h
    exact hne (Fin.ext h)
  have heqVal : row[i.val] = row[j.val] := heq
  let pair : (ℕ × ℕ) × (ℕ × ℕ) :=
    ((i.val, row[i.val]), (j.val, row[j.val]))
  have hcandidate : pair ∈
      (row.mapIdx fun k a => (k, a)).flatMap fun first =>
        (row.mapIdx fun k b => (k, b)).map fun second =>
          (first, second) := by
    apply List.mem_flatMap.mpr
    refine ⟨(i.val, row[i.val]), ?_, ?_⟩
    · exact List.mem_mapIdx.mpr ⟨i.val, hi, rfl⟩
    · exact List.mem_map.mpr
        ⟨(j.val, row[j.val]), List.mem_mapIdx.mpr ⟨j.val, hj, rfl⟩,
          rfl⟩
  have hfilter : pair ∈
      (((row.mapIdx fun k a => (k, a)).flatMap fun first =>
        (row.mapIdx fun k b => (k, b)).map fun second =>
          (first, second)).filter numericCollision) := by
    apply List.mem_filter.mpr
    exact ⟨hcandidate,
      by simp [numericCollision, pair, hneVal, heqVal]⟩
  cases hfiltered :
      ((row.mapIdx fun k a => (k, a)).flatMap fun first =>
        (row.mapIdx fun k b => (k, b)).map fun second =>
          (first, second)).filter numericCollision with
  | nil => simp [hfiltered] at hfilter
  | cons head tail =>
      refine ⟨head, ?_⟩
      rw [numericFirstCollisionProgram_run, hfiltered]
      rfl

end SymPlGH.Bridge
