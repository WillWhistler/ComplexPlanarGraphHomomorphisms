module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentGroupDriverProgram
public import SymPlGH.Problem.CaiChen.CaiChenFrameNextValueProgram

/-!
# Progress invariants of the physical adjacent-group driver

The source frame and selected anchor stay visible in the theorem
hypotheses. Each successful step removes an entire co-prefix group,
so a selected unhandled root strictly decreases the remaining-list
length. The driver cannot reintroduce a removed value.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- No step adds a new remaining value, including the no-anchor and
empty-list branches on malformed input. -/
theorem adjacentGroupDriverStep_remaining_subset
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (value : Fin d)
    (hvalue : value ∈
      ((adjacentGroupDriverStepProgram d default
        operation binary).run
          ((source, left),
            (remaining, accumulated))).2.1) :
    value ∈ remaining := by
  rw [adjacentGroupDriverStepProgram_run] at hvalue
  cases hselected : remaining.head?.bind
      (fun root =>
        source.2.find? (fun row =>
          decide (row[adjacentOldCoordinate
            binary left]? = some root))) with
  | none => simpa [hselected] using hvalue
  | some anchor =>
      simp [hselected,
        adjacentGroupRemoveProgram_run]
        at hvalue
      exact hvalue.1

/-- The source and numeric swap index are immutable through one
physical group step. -/
theorem adjacentGroupDriverStep_context
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d))) :
    ((adjacentGroupDriverStepProgram d default
      operation binary).run
        ((source, left),
          (remaining, accumulated))).1 =
      (source, left) := by
  rw [adjacentGroupDriverStepProgram_run]
  cases hselected : remaining.head?.bind
      (fun root =>
        source.2.find? (fun row =>
          decide (row[adjacentOldCoordinate
            binary left]? = some root))) <;>
    simp [hselected]

/-- Once an actual source-frame anchor is selected for the first
unhandled value, the remaining physical list strictly shrinks.
The selected row is decoded through the source frame, so the
adjacent-group exactness theorem is applied to a related tuple. -/
theorem adjacentGroupDriverStep_strict_of_selected
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (binary : Bool)
    (root : Fin d) (rest : List (Fin d))
    (accumulated : List (List (Fin d)))
    (anchorRow : List (Fin d))
    (hselected :
      (adjacentAnchorAtValueProgram d).run
        ((adjacentOldCoordinate binary left.val,
          root), rows) = some anchorRow) :
    (((adjacentGroupDriverStepProgram d default
      operation binary).run
        (((markers, rows), left.val),
          (root :: rest, accumulated))).2.1).length <
      (root :: rest).length := by
  cases binary with
  | false =>
      have hrightSelected :
          (adjacentAnchorAtValueProgram d).run
            ((right.val, root), rows) =
              some anchorRow := by
        simpa [adjacentOldCoordinate, hnext]
          using hselected
      obtain ⟨anchor, hrow, hrelation,
        hrootValue⟩ :=
        adjacentAnchorAtValueProgram_sound_of_frame
          default relation rows hrows hframe
          right root anchorRow hrightSelected
      have hroot : anchor right ∈ root :: rest := by
        simp [hrootValue]
      have hstrict :=
        adjacentUnaryGroupStepProgram_strict
          default operation hmalTsev relation
          hpreserves markers hlen rows hrows
          hframe left right hnext anchor hrelation
          (root :: rest) hroot
      rw [adjacentUnaryGroupStepProgram_run]
        at hstrict
      rw [adjacentGroupDriverStepProgram_run_selected
        d default operation false
          (markers, rows) left.val root rest
          accumulated anchorRow hselected]
      simpa [hrow] using hstrict
  | true =>
      have hleftSelected :
          (adjacentAnchorAtValueProgram d).run
            ((left.val, root), rows) =
              some anchorRow := by
        simpa [adjacentOldCoordinate] using
          hselected
      obtain ⟨anchor, hrow, hrelation,
        hrootValue⟩ :=
        adjacentAnchorAtValueProgram_sound_of_frame
          default relation rows hrows hframe
          left root anchorRow hleftSelected
      have hroot : anchor left ∈ root :: rest := by
        simp [hrootValue]
      have hstrict :=
        adjacentBinaryGroupStepProgram_strict
          default operation hmalTsev relation
          hpreserves markers hlen rows hrows
          hframe left right hnext anchor hrelation
          (root :: rest) hroot
      rw [adjacentBinaryGroupStepProgram_run]
        at hstrict
      rw [adjacentGroupDriverStepProgram_run_selected
        d default operation true
          (markers, rows) left.val root rest
          accumulated anchorRow hselected]
      simpa [hrow] using hstrict

/-- The frame's coordinate coverage supplies the selected anchor
automatically for every observed unhandled root. -/
theorem adjacentGroupDriverStep_strict_of_observed
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (binary : Bool)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hremaining : remaining ≠ [])
    (hObserved : ∀ value ∈ remaining,
      ∃ target : Fin n → Fin d,
        relation target ∧
          target (if binary then left else right) =
            value) :
    (((adjacentGroupDriverStepProgram d default
      operation binary).run
        (((markers, rows), left.val),
          (remaining, accumulated))).2.1).length <
      remaining.length := by
  cases binary with
  | false =>
      cases remaining with
      | nil => contradiction
      | cons root rest =>
          obtain ⟨target, htarget, hroot⟩ :=
            hObserved root (by simp)
          obtain ⟨anchorRow, hselected⟩ :=
            adjacentAnchorAtValueProgram_exists_of_observed
              relation rows hframe right root
              target htarget (by simpa using hroot)
          exact adjacentGroupDriverStep_strict_of_selected
            default operation hmalTsev relation
            hpreserves markers hlen rows hrows
            hframe left right hnext false root rest
            accumulated anchorRow
            (by simpa [adjacentOldCoordinate,
              hnext] using hselected)
  | true =>
      cases remaining with
      | nil => contradiction
      | cons root rest =>
          obtain ⟨target, htarget, hroot⟩ :=
            hObserved root (by simp)
          obtain ⟨anchorRow, hselected⟩ :=
            adjacentAnchorAtValueProgram_exists_of_observed
              relation rows hframe left root
              target htarget (by simpa using hroot)
          exact adjacentGroupDriverStep_strict_of_selected
            default operation hmalTsev relation
            hpreserves markers hlen rows hrows
            hframe left right hnext true root rest
            accumulated anchorRow
            (by simpa [adjacentOldCoordinate]
              using hselected)

/-- A bounded run exhausts any list of observed old-coordinate
values whose physical length fits the fixed fuel. Each successful
step strictly decreases that length; the empty state stays empty. -/
theorem adjacentGroupDriverRounds_empty
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (binary : Bool)
    (fuel : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hbound : remaining.length ≤ fuel)
    (hObserved : ∀ value ∈ remaining,
      ∃ target : Fin n → Fin d,
        relation target ∧
          target (if binary then left else right) =
            value) :
    ((adjacentGroupDriverRoundsProgram d default
      operation binary fuel).run
        (((markers, rows), left.val),
          (remaining, accumulated))).2.1 = [] := by
  induction fuel generalizing remaining accumulated with
  | zero =>
      have hempty : remaining = [] := by
        cases remaining with
        | nil => rfl
        | cons value rest => simp at hbound
      subst remaining
      rfl
  | succ fuel ih =>
      rw [adjacentGroupDriverRoundsProgram_run_succ]
      let next :=
        (adjacentGroupDriverStepProgram d default
          operation binary).run
            (((markers, rows), left.val),
              (remaining, accumulated))
      have hcontext : next.1 =
          ((markers, rows), left.val) :=
        adjacentGroupDriverStep_context d default
          operation binary (markers, rows)
          left.val remaining accumulated
      have hsubset : ∀ value ∈ next.2.1,
          value ∈ remaining := by
        intro value hvalue
        exact adjacentGroupDriverStep_remaining_subset
          d default operation binary (markers, rows)
          left.val remaining accumulated value
            hvalue
      have hObservedNext : ∀ value ∈ next.2.1,
          ∃ target : Fin n → Fin d,
            relation target ∧
              target
                (if binary then left else right) =
                  value := by
        intro value hvalue
        exact hObserved value (hsubset value hvalue)
      have hboundNext : next.2.1.length ≤ fuel := by
        by_cases hempty : remaining = []
        · subst remaining
          have hfixed : next =
              (((markers, rows), left.val),
                ([], accumulated)) :=
            adjacentGroupDriverStepProgram_run_empty
              d default operation binary
              (markers, rows) left.val accumulated
          simp [hfixed]
        · have hstrict :=
            adjacentGroupDriverStep_strict_of_observed
              default operation hmalTsev relation
              hpreserves markers hlen rows hrows
              hframe left right hnext binary
              remaining accumulated hempty
                hObserved
          change next.2.1.length <
            remaining.length at hstrict
          omega
      have hnextEq : next =
          (((markers, rows), left.val), next.2) := by
        have heta : next =
            (next.1, next.2) := by
          cases next
          rfl
        rw [hcontext] at heta
        exact heta
      change (adjacentGroupDriverRoundsProgram
        d default operation binary fuel).run
          next |>.2.1 = []
      rw [hnextEq]
      exact ih next.2.1 next.2.2
        hboundNext hObservedNext

/-- In particular the concrete fixed-`d` program finishes whenever
the input list has at most `d` observed values. -/
theorem adjacentGroupDriverBounded_empty
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (binary : Bool)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hbound : remaining.length ≤ d)
    (hObserved : ∀ value ∈ remaining,
      ∃ target : Fin n → Fin d,
        relation target ∧
          target (if binary then left else right) =
            value) :
    ((adjacentGroupDriverBoundedProgram d default
      operation binary).run
        (((markers, rows), left.val),
          (remaining, accumulated))).2.1 = [] :=
  adjacentGroupDriverRounds_empty default
    operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe left right
    hnext binary d remaining accumulated
      hbound hObserved

/-- A physical coordinate scan of a source frame supplies an
observed-only, duplicate-free initial remaining list of length at
most the fixed domain size. -/
theorem adjacentFrameObservedValues_certified
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) :
    let remaining :=
      (frameNextValuesProgram d).run
        (index.val, rows)
    remaining.length ≤ d ∧
      ∀ value ∈ remaining,
        ∃ target : Fin n → Fin d,
          relation target ∧ target index = value := by
  let remaining :=
    (frameNextValuesProgram d).run
      (index.val, rows)
  have hnodup : remaining.Nodup := by
    exact dedupFramedList_run_nodup
      (finBitEncoding d) _
  refine ⟨by simpa using hnodup.length_le_card,
    ?_⟩
  intro value hvalue
  exact (frameNextValuesProgram_exact_of_rawFrame
    default relation rows hrows hframe index value).mp
      hvalue

/-- The concrete fixed-`d` group loop empties the actual observed
coordinate list from the supplied frame, with no class-label oracle. -/
theorem adjacentGroupDriverBounded_observed_empty
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (binary : Bool)
    (accumulated : List (List (Fin d))) :
    let oldIndex := if binary then left else right
    let remaining :=
      (frameNextValuesProgram d).run
        (oldIndex.val, rows)
    ((adjacentGroupDriverBoundedProgram d default
      operation binary).run
        (((markers, rows), left.val),
          (remaining, accumulated))).2.1 = [] := by
  let oldIndex := if binary then left else right
  let remaining :=
    (frameNextValuesProgram d).run
      (oldIndex.val, rows)
  obtain ⟨hbound, hObserved⟩ :=
    adjacentFrameObservedValues_certified
      default relation rows hrows hframe oldIndex
  exact adjacentGroupDriverBounded_empty
    default operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe left right
    hnext binary remaining accumulated hbound
    (by
      intro value hvalue
      simpa only [oldIndex] using
        hObserved value hvalue)

end SymPlGH.Problem.CaiChen
