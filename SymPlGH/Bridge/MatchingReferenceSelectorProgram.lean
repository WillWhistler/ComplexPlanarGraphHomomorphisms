module

public import SymPlGH.Bridge.MatchingPruneFoldProgram
public import SymPlGH.Problem.Matching.MatchingPruneScheduleProgram

/-!
# Complete standard TM2 reference-matching selector program

The schedule is printed from the physical right-row list, then one
threaded fold performs every masked Pfaffian query. Its output is a
Boolean list aligned with the original right-row positions. The
semantic perfect-matching theorem is connected in the following module.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev B_matchingReferenceSelectorProgram := boolBitEncoding
abbrev N_matchingReferenceSelectorProgram := natBitEncoding
abbrev bitsEncoding_matchingReferenceSelectorProgram := listBitEncoding B_matchingReferenceSelectorProgram
abbrev indicesEncoding := listBitEncoding N_matchingReferenceSelectorProgram
abbrev scheduleEncoding :=
  prodBitEncoding bitsEncoding_matchingReferenceSelectorProgram indicesEncoding
noncomputable abbrev MatchingReferenceSelectorProgram.requestEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding rawCodeBitEncoding
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      bitsEncoding_matchingReferenceSelectorProgram)
open MatchingReferenceSelectorProgram

/-- Project the public RawCode and print the Boolean initialization and
quadratic deletion schedule. -/
noncomputable def rawMatchingPruneScheduleProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (RawCode × (List P.K × List Bool))
      (List Bool × List ℕ)
      (requestEncoding P) scheduleEncoding :=
  rawCodeMatchingPruneScheduleProgram.comp
    (projectFirst rawCodeBitEncoding
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        bitsEncoding_matchingReferenceSelectorProgram))

/-- The prune schedule is the all-true mask on the edges together with `n + 1` sweeps over the `n`
    edge indices. -/
@[simp] theorem rawMatchingPruneScheduleProgram_run
    {d : ℕ} (P : Presentation d)
    (request : RawCode × (List P.K × List Bool)) :
    (rawMatchingPruneScheduleProgram P).run request =
      (List.replicate request.1.right.length true,
        (List.replicate (request.1.right.length + 1)
          (List.range request.1.right.length)).flatten) := by
  simp [rawMatchingPruneScheduleProgram]

/-- Exact-byte transport from the raw request to its validity subtype. -/
noncomputable def validMatchingPruneScheduleProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees)
      (List Bool × List ℕ)
      (validEvenMatchingRequestEncoding P degrees)
      scheduleEncoding where
  run request := (rawMatchingPruneScheduleProgram P).run
    request.val
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (raw := (rawMatchingPruneScheduleProgram P).outputSize)
      (inputMap := Subtype.val)
      (rawFunction := (rawMatchingPruneScheduleProgram P).run)
      (function := fun request :
        ValidEvenMatchingRequest P degrees =>
        (rawMatchingPruneScheduleProgram P).run request.val)
    · intro request
      rfl
    · intro request
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (raw := (rawMatchingPruneScheduleProgram P).polytime)
      (inputMap := Subtype.val)
      (rawFunction := (rawMatchingPruneScheduleProgram P).run)
      (function := fun request :
        ValidEvenMatchingRequest P degrees =>
        (rawMatchingPruneScheduleProgram P).run request.val)
    · intro request
      rfl
    · intro request
      rfl

/-- The valid prune schedule is the all-true mask on the edges together with `n + 1` sweeps over
    the `n` edge indices. -/
@[simp] theorem validMatchingPruneScheduleProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    (validMatchingPruneScheduleProgram P degrees).run request =
      (List.replicate request.val.1.right.length true,
        (List.replicate (request.val.1.right.length + 1)
          (List.range request.val.1.right.length)).flatten) := by
  exact rawMatchingPruneScheduleProgram_run P request.val

/-- A complete standard TM2 selector with a Boolean output mask. -/
noncomputable def validEvenMatchingReferenceMaskProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees)
      (List Bool)
      (validEvenMatchingRequestEncoding P degrees)
      bitsEncoding_matchingReferenceSelectorProgram := by
  let schedule := validMatchingPruneScheduleProgram P degrees
  let initial :=
    (projectFirst bitsEncoding_matchingReferenceSelectorProgram indicesEncoding).comp schedule
  let indices :=
    (projectSecond bitsEncoding_matchingReferenceSelectorProgram indicesEncoding).comp schedule
  let state :=
    (Program.identity
      (validEvenMatchingRequestEncoding P degrees)).fanout
      initial
  let fold := (matchingPruneFoldProgram P degrees).comp
    (state.fanout indices)
  exact (projectSecond
    (validEvenMatchingRequestEncoding P degrees)
    bitsEncoding_matchingReferenceSelectorProgram).comp fold

private theorem matchingPruneFold_second
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    (bits : List Bool) (indices : List ℕ) :
    (indices.foldl
      (fun current index =>
        matchingPruneStep P degrees current index)
      (request, bits)).2 =
    indices.foldl
      (fun current index =>
        (matchingPruneStep P degrees
          (request, current) index).2)
      bits := by
  induction indices generalizing bits with
  | nil => rfl
  | cons index rest ih =>
      simp only [List.foldl_cons]
      let next := matchingPruneStep P degrees
        (request, bits) index
      have hnext : next = (request, next.2) := by
        exact Prod.ext
          (matchingPruneStep_request
            P degrees (request, bits) index) rfl
      change (rest.foldl
        (fun current row =>
          matchingPruneStep P degrees current row)
        next).2 =
        rest.foldl
          (fun current row =>
            (matchingPruneStep P degrees
              (request, current) row).2)
          next.2
      rw [hnext]
      exact ih next.2

/-- The reference mask program computes the reference matching mask. -/
@[simp] theorem validEvenMatchingReferenceMaskProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    (validEvenMatchingReferenceMaskProgram
      P degrees).run request =
      ((List.replicate (request.val.1.right.length + 1)
          (List.range request.val.1.right.length)).flatten).foldl
        (fun bits index =>
          (matchingPruneStep P degrees
            (request, bits) index).2)
        (List.replicate request.val.1.right.length true) := by
  simp [validEvenMatchingReferenceMaskProgram,
    matchingPruneFoldProgram_run,
    validMatchingPruneScheduleProgram_run]
  exact matchingPruneFold_second P degrees request _ _

end SymPlGH.Bridge
