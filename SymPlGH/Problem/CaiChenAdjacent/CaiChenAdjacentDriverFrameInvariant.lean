module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentGroupDriverCorrect
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentGroupPairInvariant

/-!
# Pair coverage through the physical adjacent group driver

The actual driver selects an anchor from the source frame, then
removes one exact co-prefix group and appends its complete witness
rows. This module instantiates the abstract pair invariant at one
physical transition and carries it through the fixed-domain loop.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The unary controller step preserves pair coverage. Its selected
anchor is decoded from the actual source frame. -/
theorem adjacentUnaryDriverStep_pairInvariant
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
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hinvariant : AdjacentGroupPairInvariant
      (SwappedRelation relation left right) left
      remaining accumulated) :
    let next :=
      (adjacentGroupDriverStepProgram d default
        operation false).run
          (((markers, rows), left.val),
            (remaining, accumulated))
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right) left
      next.2.1 next.2.2 := by
  cases remaining with
  | nil =>
      rw [adjacentGroupDriverStepProgram_run_empty]
      exact hinvariant
  | cons root rest =>
      cases hfind : rows.find? (fun row =>
          decide (row[right.val]? = some root)) with
      | none =>
          rw [adjacentGroupDriverStepProgram_run]
          simpa [adjacentOldCoordinate, ← hnext,
            hfind] using hinvariant
      | some anchorRow =>
          have hselected :
              (adjacentAnchorAtValueProgram d).run
                ((right.val, root), rows) =
                  some anchorRow := by
            rw [adjacentAnchorAtValueProgram_run_find]
            exact hfind
          obtain ⟨anchor, hrow, hrelation, _⟩ :=
            adjacentAnchorAtValueProgram_sound_of_frame
              default relation rows hrows hframe
              right root anchorRow hselected
          have hselected' :
              (adjacentAnchorAtValueProgram d).run
                ((adjacentOldCoordinate false left.val,
                  root), rows) = some anchorRow := by
            simpa [adjacentOldCoordinate, ← hnext]
              using hselected
          rw [adjacentGroupDriverStepProgram_run_selected
            d default operation false (markers, rows)
              left.val root rest accumulated anchorRow
                hselected']
          simpa [hrow] using
            (adjacentUnaryGroupPairInvariant_step
              default operation hmalTsev relation
              hpreserves markers hlen rows hrows
              hframe left right hnext anchor hrelation
              (root :: rest) accumulated hinvariant)

/-- The binary controller step preserves pair coverage, using the
same source-frame anchor and the old-right filter. -/
theorem adjacentBinaryDriverStep_pairInvariant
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
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hinvariant : AdjacentGroupPairInvariant
      (SwappedRelation relation left right) right
      remaining accumulated) :
    let next :=
      (adjacentGroupDriverStepProgram d default
        operation true).run
          (((markers, rows), left.val),
            (remaining, accumulated))
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right) right
      next.2.1 next.2.2 := by
  cases remaining with
  | nil =>
      rw [adjacentGroupDriverStepProgram_run_empty]
      exact hinvariant
  | cons root rest =>
      cases hfind : rows.find? (fun row =>
          decide (row[left.val]? = some root)) with
      | none =>
          rw [adjacentGroupDriverStepProgram_run]
          simpa [adjacentOldCoordinate,
            hfind] using hinvariant
      | some anchorRow =>
          have hselected :
              (adjacentAnchorAtValueProgram d).run
                ((left.val, root), rows) =
                  some anchorRow := by
            rw [adjacentAnchorAtValueProgram_run_find]
            exact hfind
          obtain ⟨anchor, hrow, hrelation, _⟩ :=
            adjacentAnchorAtValueProgram_sound_of_frame
              default relation rows hrows hframe
              left root anchorRow hselected
          rw [adjacentGroupDriverStepProgram_run_selected
            d default operation true (markers, rows)
              left.val root rest accumulated anchorRow
                (by simpa [adjacentOldCoordinate]
                  using hselected)]
          simpa [hrow] using
            (adjacentBinaryGroupPairInvariant_step
              default operation hmalTsev relation
              hpreserves markers hlen rows hrows
              hframe left right hnext anchor hrelation
              (root :: rest) accumulated hinvariant)

/-- Both fixed controller modes preserve the same pair invariant at
their respective new-order affected coordinate. -/
theorem adjacentDriverStep_pairInvariant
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
    (hinvariant : AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      remaining accumulated) :
    let next :=
      (adjacentGroupDriverStepProgram d default
        operation binary).run
          (((markers, rows), left.val),
            (remaining, accumulated))
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      next.2.1 next.2.2 := by
  cases binary with
  | false =>
      exact adjacentUnaryDriverStep_pairInvariant
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext remaining accumulated
        hinvariant
  | true =>
      exact adjacentBinaryDriverStep_pairInvariant
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext remaining accumulated
        hinvariant

/-- Any fixed number of physical group rounds preserves pair
coverage. The source relation and frame are immutable context. -/
theorem adjacentDriverRounds_pairInvariant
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
    (binary : Bool) (fuel : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (hinvariant : AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      remaining accumulated) :
    let final :=
      (adjacentGroupDriverRoundsProgram d default
        operation binary fuel).run
          (((markers, rows), left.val),
            (remaining, accumulated))
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      final.2.1 final.2.2 := by
  induction fuel generalizing remaining accumulated with
  | zero => exact hinvariant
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
      have hnextInvariant : AdjacentGroupPairInvariant
          (SwappedRelation relation left right)
          (if binary then right else left)
          next.2.1 next.2.2 :=
        adjacentDriverStep_pairInvariant
          default operation hmalTsev relation
          hpreserves markers hlen rows hrows hframe
          left right hnext binary remaining
          accumulated hinvariant
      have hnextEq : next =
          (((markers, rows), left.val), next.2) := by
        have heta : next = (next.1, next.2) := by
          cases next
          rfl
        rw [hcontext] at heta
        exact heta
      change AdjacentGroupPairInvariant
        (SwappedRelation relation left right)
        (if binary then right else left)
        ((adjacentGroupDriverRoundsProgram d default
          operation binary fuel).run next).2.1
        ((adjacentGroupDriverRoundsProgram d default
          operation binary fuel).run next).2.2
      rw [hnextEq]
      exact ih next.2.1 next.2.2 hnextInvariant

/-- At initialization every co-prefix pair remains unhandled: the
source frame's value scan is exact at the corresponding old
coordinate. The initial swapped rows may be supplied independently. -/
theorem adjacentDriverInitial_pairInvariant
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (binary : Bool)
    (initialRows : List (List (Fin d))) :
    AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      ((frameNextValuesProgram d).run
        ((if binary then left else right).val, rows))
      initialRows := by
  intro firstValue secondValue hpair
  rcases hpair with ⟨first, second,
    hfirst, hsecond, hvalueFirst, hvalueSecond, _⟩
  left
  cases binary with
  | false =>
      constructor
      · apply (frameNextValuesProgram_exact_of_rawFrame
          default relation rows hrows hframe
          right firstValue).2
        exact ⟨swapTuple left right first, hfirst,
          by simpa using hvalueFirst⟩
      · apply (frameNextValuesProgram_exact_of_rawFrame
          default relation rows hrows hframe
          right secondValue).2
        exact ⟨swapTuple left right second, hsecond,
          by simpa using hvalueSecond⟩
  | true =>
      constructor
      · apply (frameNextValuesProgram_exact_of_rawFrame
          default relation rows hrows hframe
          left firstValue).2
        exact ⟨swapTuple left right first, hfirst,
          by simpa using hvalueFirst⟩
      · apply (frameNextValuesProgram_exact_of_rawFrame
          default relation rows hrows hframe
          left secondValue).2
        exact ⟨swapTuple left right second, hsecond,
          by simpa using hvalueSecond⟩

/-- Once the concrete fixed-`d` driver has exhausted its observed
values, every co-prefix pair at the affected level has two complete
printed rows sharing the required earlier prefix. -/
theorem adjacentGroupDriverObservedProgram_framePair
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
    (first second : Fin d)
    (hpair : CoPrefixAt
      (SwappedRelation relation left right)
      (if binary then right else left)
      first second) :
    AdjacentFramePairAt
      ((adjacentGroupDriverObservedProgram d default
        operation binary).run
          ((markers, rows), left.val)).2.2
      (if binary then right else left)
      first second := by
  let initialRows :=
    (adjacentSwapRowsProgram d default).run
      (rows, (left.val, right.val))
  let initialRemaining :=
    (frameNextValuesProgram d).run
      ((if binary then left else right).val, rows)
  let final :=
    (adjacentGroupDriverBoundedProgram d default
      operation binary).run
        (((markers, rows), left.val),
          (initialRemaining, initialRows))
  have hinitial : AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      initialRemaining initialRows :=
    adjacentDriverInitial_pairInvariant default
      relation rows hrows hframe left right binary
        initialRows
  have hfinal : AdjacentGroupPairInvariant
      (SwappedRelation relation left right)
      (if binary then right else left)
      final.2.1 final.2.2 :=
    adjacentDriverRounds_pairInvariant default
      operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe left right
      hnext binary d initialRemaining initialRows
        hinitial
  have hempty : final.2.1 = [] :=
    adjacentGroupDriverBounded_observed_empty
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext binary initialRows
  have hcovered : AdjacentFramePairAt final.2.2
      (if binary then right else left)
      first second := by
    rcases hfinal first second hpair with
      hremaining | hcovered
    · rw [hempty] at hremaining
      simp at hremaining
    · exact hcovered
  rw [adjacentGroupDriverObservedProgram_run]
  cases binary <;>
    simpa [initialRows, initialRemaining, final,
      adjacentGroupDriverBoundedProgram,
      adjacentOldCoordinate, hnext] using hcovered

end SymPlGH.Problem.CaiChen
