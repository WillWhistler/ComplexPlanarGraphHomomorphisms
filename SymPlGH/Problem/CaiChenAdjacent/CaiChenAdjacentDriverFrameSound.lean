module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentDriverFrameInvariant

/-!
# Relation soundness of the physical adjacent frame driver

Pair coverage establishes the common-prefix half of a frame. This
module checks the other half: every row emitted by the source-paid
driver is complete and belongs to the swapped relation. The source
frame, related selected anchors, and Mal'tsev preservation remain
explicit throughout.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Every physical row decodes to a tuple in the given relation. -/
def AdjacentRowsSound {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d))) : Prop :=
  ∀ row ∈ rows,
    ∃ tuple : Fin n → Fin d,
      row = List.ofFn tuple ∧ relation tuple

/-- The initial physical swap of source-frame rows is sound. -/
theorem adjacentInitialRows_sound
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n) :
    AdjacentRowsSound
      (SwappedRelation relation left right)
      ((adjacentSwapRowsProgram d default).run
        (rows, (left.val, right.val))) := by
  intro row hrow
  apply adjacentSwapRowsProgram_sound default
    relation rows _ left right row hrow
  intro source hsource
  let tuple := malTsevRowTuple default n source
  have hencoded : List.ofFn tuple = source :=
    malTsevRowTuple_ofFn default source
      (hrows source hsource)
  exact ⟨tuple, hencoded.symm,
    hframe.subset tuple (hencoded ▸ hsource)⟩

/-- The complete rows of either affected group batch are sound. -/
theorem adjacentDriverBatch_sound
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
    (anchor : Fin n → Fin d) :
    AdjacentRowsSound
      (SwappedRelation relation left right)
      ((if binary then
          adjacentBinaryWitnessRowsProgram d default
            operation
        else
          adjacentUnaryWitnessRowsProgram d default
            operation).run
              ((markers, rows),
                (left.val, List.ofFn anchor))) := by
  cases binary with
  | false =>
      intro row hrow
      exact adjacentUnaryWitnessRowsProgram_sound
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext anchor row hrow
  | true =>
      intro row hrow
      exact adjacentBinaryWitnessRowsProgram_sound
        default operation hmalTsev relation
        hpreserves markers hlen rows hrows hframe
        left right hnext anchor row hrow

/-- One physical controller step preserves soundness of all rows
accumulated so far, including either branch of anchor selection. -/
theorem adjacentDriverStep_soundRows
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
    (hsound : AdjacentRowsSound
      (SwappedRelation relation left right)
      accumulated) :
    AdjacentRowsSound
      (SwappedRelation relation left right)
      ((adjacentGroupDriverStepProgram d default
        operation binary).run
          (((markers, rows), left.val),
            (remaining, accumulated))).2.2 := by
  cases remaining with
  | nil =>
      rw [adjacentGroupDriverStepProgram_run_empty]
      exact hsound
  | cons root rest =>
      cases hfind : rows.find? (fun row =>
          decide (row[adjacentOldCoordinate binary
            left.val]? = some root)) with
      | none =>
          rw [adjacentGroupDriverStepProgram_run]
          simpa [hfind] using hsound
      | some anchorRow =>
          have hselected :
              (adjacentAnchorAtValueProgram d).run
                ((adjacentOldCoordinate binary
                  left.val, root), rows) =
                    some anchorRow := by
            rw [adjacentAnchorAtValueProgram_run_find]
            exact hfind
          let oldIndex : Fin n :=
            if binary then left else right
          have hselectedOld :
              (adjacentAnchorAtValueProgram d).run
                ((oldIndex.val, root), rows) =
                  some anchorRow := by
            cases binary <;>
              simpa [oldIndex,
                adjacentOldCoordinate, hnext] using
                  hselected
          obtain ⟨anchor, hrow, hrelation, _⟩ :=
            adjacentAnchorAtValueProgram_sound_of_frame
              default relation rows hrows hframe
              oldIndex root anchorRow hselectedOld
          rw [adjacentGroupDriverStepProgram_run_selected
            d default operation binary
              (markers, rows) left.val root rest
              accumulated anchorRow hselected]
          intro row hmember
          rcases List.mem_append.mp hmember with
            hacc | hbatch
          · exact hsound row hacc
          · rw [hrow] at hbatch
            exact adjacentDriverBatch_sound default
              operation hmalTsev relation
              hpreserves markers hlen rows hrows
              hframe left right hnext binary
              anchor row hbatch

/-- The source relation is unchanged through every controller
round, so row soundness propagates through a fixed composition. -/
theorem adjacentDriverRounds_soundRows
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
    (hsound : AdjacentRowsSound
      (SwappedRelation relation left right)
      accumulated) :
    AdjacentRowsSound
      (SwappedRelation relation left right)
      ((adjacentGroupDriverRoundsProgram d default
        operation binary fuel).run
          (((markers, rows), left.val),
            (remaining, accumulated))).2.2 := by
  induction fuel generalizing remaining accumulated with
  | zero => exact hsound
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
      have hnextSound : AdjacentRowsSound
          (SwappedRelation relation left right)
          next.2.2 :=
        adjacentDriverStep_soundRows default
          operation hmalTsev relation hpreserves
          markers hlen rows hrows hframe
          left right hnext binary remaining
            accumulated hsound
      have hnextEq : next =
          (((markers, rows), left.val), next.2) := by
        have heta : next = (next.1, next.2) := by
          cases next
          rfl
        rw [hcontext] at heta
        exact heta
      change AdjacentRowsSound
        (SwappedRelation relation left right)
        ((adjacentGroupDriverRoundsProgram d default
          operation binary fuel).run next).2.2
      rw [hnextEq]
      exact ih next.2.1 next.2.2 hnextSound

/-- Every output row of the source-paid observed-value driver is a
complete tuple of the swapped source relation. -/
theorem adjacentGroupDriverObservedProgram_soundRows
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
    (binary : Bool) :
    AdjacentRowsSound
      (SwappedRelation relation left right)
      ((adjacentGroupDriverObservedProgram d default
        operation binary).run
          ((markers, rows), left.val)).2.2 := by
  rw [adjacentGroupDriverObservedProgram_run]
  have hinitial := adjacentInitialRows_sound
    default relation rows hrows hframe left right
  have hfinal := adjacentDriverRounds_soundRows
    default operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe left right
    hnext binary d
    ((frameNextValuesProgram d).run
      ((if binary then left else right).val, rows))
    ((adjacentSwapRowsProgram d default).run
      (rows, (left.val, right.val))) hinitial
  cases binary <;>
    simpa [adjacentGroupDriverBoundedProgram,
      adjacentOldCoordinate, hnext] using hfinal

end SymPlGH.Problem.CaiChen
