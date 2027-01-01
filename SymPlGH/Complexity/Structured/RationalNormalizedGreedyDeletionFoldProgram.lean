module

public import SymPlGH.Complexity.Structured.RationalNormalizedGreedyDeletionStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Encoding.ListSizeMonotone
public import Mathlib.Tactic

/-!
# Polynomial-time physical greedy deletion fold

The step only erases physically present row entries, one marker, and
one original-index map entry. Thus every intermediate encoded state
fits in the initial encoded state, even on malformed inputs. The
threaded-list fold is consequently a standard polynomial-time TM2.
The public source printer supplies descending original indices; each
one still has the same physical position when it is scanned.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured


open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalNormalizedGreedyDeletionFoldProgram.Q := ratBitEncoding
open RationalNormalizedGreedyDeletionFoldProgram
abbrev RationalNormalizedGreedyDeletionFoldProgram.QL := listBitEncoding Q
abbrev RationalNormalizedGreedyDeletionFoldProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedGreedyDeletionFoldProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedGreedyDeletionFoldProgram.NL := listBitEncoding natBitEncoding
abbrev RationalNormalizedGreedyDeletionFoldProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedGreedyDeletionFoldProgram.Raw := prodBitEncoding Basic UL
abbrev RationalNormalizedGreedyDeletionFoldProgram.State := prodBitEncoding Raw NL
abbrev RationalNormalizedGreedyDeletionFoldProgram.RawValue :=
  (List (List ℚ) × List ℚ) × List Unit
abbrev RationalNormalizedGreedyDeletionFoldProgram.StateValue := RawValue × List ℕ

/-- Deleting a column from every physical row and from the marker
frame cannot enlarge the complete encoded source. -/
theorem rationalNormalizedColumnDeletion_size_le
    (raw : RawValue) (index : ℕ) :
    Raw.size
      (rationalNormalizedColumnDeletionProgram.run
        (raw, index)) ≤ Raw.size raw := by
  rcases raw with ⟨⟨rows, rhs⟩, markers⟩
  rw [rationalNormalizedColumnDeletionProgram_run]
  have hrows :
      QLL.size (rows.map fun row => row.eraseIdx index) ≤
        QLL.size rows :=
    listBitEncoding_size_map_le QL QL rows
      (fun row => row.eraseIdx index)
      (fun row _ => listBitEncoding_size_eraseIdx_le Q row index)
  have hmarkers :
      UL.size (markers.eraseIdx index) ≤ UL.size markers :=
    listBitEncoding_size_eraseIdx_le unitBitEncoding markers index
  simp only [prodBitEncoding_size]
  omega

/-- Every greedy step shrinks or retains the complete state word. -/
theorem rationalNormalizedGreedyDeletionStep_size_le
    (state : StateValue) (index : ℕ) :
    State.size
      (rationalNormalizedGreedyDeletionStepProgram.run
        (state, index)) ≤ State.size state := by
  rcases state with ⟨raw, survivors⟩
  rw [rationalNormalizedGreedyDeletionStepProgram_run]
  split_ifs
  · have hraw := rationalNormalizedColumnDeletion_size_le raw index
    have hsurvivors :
        NL.size (survivors.eraseIdx index) ≤
          NL.size survivors :=
      listBitEncoding_size_eraseIdx_le
        natBitEncoding survivors index
    simp only [prodBitEncoding_size] at hraw ⊢
    omega
  · exact le_refl _

private theorem rationalNormalizedGreedyDeletion_stateAfter_size_le
    (initial : StateValue) (indices : List ℕ) :
    State.size
      (indices.foldl (fun state index =>
        rationalNormalizedGreedyDeletionStepProgram.run
          (state, index)) initial) ≤ State.size initial := by
  induction indices generalizing initial with
  | nil => exact le_refl _
  | cons index rest ih =>
      simp only [List.foldl_cons]
      exact (ih _).trans
        (rationalNormalizedGreedyDeletionStep_size_le initial index)

theorem rationalNormalizedGreedyDeletion_prefixBound :
    IntermediateStateSizeBound State natBitEncoding
      rationalNormalizedGreedyDeletionStepProgram.run
      (monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  have hstate :=
    rationalNormalizedGreedyDeletion_stateAfter_size_le
      initial consumed
  simp only [stateAfter]
  simp only [prodBitEncoding_size] at hstate
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size]
  omega

/-- A complete standard-TM2 fold over any physically supplied list of
binary column positions. -/
noncomputable def rationalNormalizedGreedyDeletionFoldProgram :
    Program (StateValue × List ℕ) StateValue
      (inputEncoding State natBitEncoding) State :=
  threadedListFold State natBitEncoding
    rationalNormalizedGreedyDeletionStepProgram 1 1
    rationalNormalizedGreedyDeletion_prefixBound

/-- The fold applies the greedy deletion step at every index in order. -/
@[simp] theorem rationalNormalizedGreedyDeletionFoldProgram_run
    (initial : StateValue) (indices : List ℕ) :
    rationalNormalizedGreedyDeletionFoldProgram.run
        (initial, indices) =
      indices.foldl
        (fun state index =>
          rationalNormalizedGreedyDeletionStepProgram.run
            (state, index)) initial := by
  simp only [rationalNormalizedGreedyDeletionFoldProgram,
    threadedListFold_run, foldWords]

/-- Generate the original index list from the physical column frame,
then reverse it so deletions of larger original indices cannot shift
the current position of a smaller one. -/
noncomputable def rationalNormalizedDescendingIndicesProgram :
    Program (List Unit) (List ℕ) UL NL :=
  (reverseFramedList natBitEncoding).comp
    ((mapFramedList
      (projectFirst natBitEncoding unitBitEncoding)).comp
      (enumerateFramedList unitBitEncoding))

/-- The program lists the column indices in decreasing order. -/
@[simp] theorem rationalNormalizedDescendingIndicesProgram_run
    (markers : List Unit) :
    rationalNormalizedDescendingIndicesProgram.run markers =
      (List.range markers.length).reverse := by
  simp [rationalNormalizedDescendingIndicesProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    Function.comp_def, List.map_coe_finRange_eq_range]

/-- Assemble a physical source with the ascending survivor map and
descending scan schedule, then run the costed fold. -/
noncomputable def rationalNormalizedGreedyDeletionSourceProgram :
    Program RawValue StateValue Raw State := by
  let markers := projectSecond Basic UL
  let ascending := (reverseFramedList natBitEncoding).comp
    rationalNormalizedDescendingIndicesProgram
  let initial := (Program.identity Raw).fanout
    (ascending.comp markers)
  let schedule := rationalNormalizedDescendingIndicesProgram.comp
    markers
  exact rationalNormalizedGreedyDeletionFoldProgram.comp
    (initial.fanout schedule)

/-- The program tries to delete every column in decreasing order, keeping each deletion that leaves
    the source feasible. -/
@[simp] theorem rationalNormalizedGreedyDeletionSourceProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    rationalNormalizedGreedyDeletionSourceProgram.run
        ((rows, rhs), markers) =
      ((List.range markers.length).reverse.foldl
        (fun state index =>
          rationalNormalizedGreedyDeletionStepProgram.run
            (state, index))
        (((rows, rhs), markers), List.range markers.length)) := by
  simp [rationalNormalizedGreedyDeletionSourceProgram,
    rationalNormalizedGreedyDeletionFoldProgram_run]

end SymPlGH.Complexity.Structured
