module

public import SymPlGH.Problem.CaiChen.CaiChenTypeCacheProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid removal of one adjacent-swap co-prefix group

The witness closure produces a physical list of coordinate values.
This machine removes exactly those values from the remaining domain
list. The group producer and its relation-specific correctness are
separate: here both lists are encoded inputs, and every scan is paid
for by their physical framed lengths.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentGroupRemovalProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentGroupRemovalProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentGroupRemovalProgram d)
abbrev Input_caiChenAdjacentGroupRemovalProgram (d : ℕ) :=
  prodBitEncoding (Row_caiChenAdjacentGroupRemovalProgram d) (Row_caiChenAdjacentGroupRemovalProgram d)
abbrev Entry_caiChenAdjacentGroupRemovalProgram (d : ℕ) :=
  prodBitEncoding (Row_caiChenAdjacentGroupRemovalProgram d) (F_caiChenAdjacentGroupRemovalProgram d)

/-- Remove precisely the supplied group values from the remaining
physical list. It is total on duplicate or malformed lists. -/
noncomputable def adjacentGroupRemoveProgram (d : ℕ) :
    Program
      (List (Fin d) × List (Fin d))
      (List (Fin d))
      (Input_caiChenAdjacentGroupRemovalProgram d) (Row_caiChenAdjacentGroupRemovalProgram d) := by
  let R := Row_caiChenAdjacentGroupRemovalProgram d
  let In := Input_caiChenAdjacentGroupRemovalProgram d
  let E := Entry_caiChenAdjacentGroupRemovalProgram d
  let remaining : Program _ (List (Fin d))
      In R := projectFirst R R
  let group : Program _ (List (Fin d))
      In R := projectSecond R R
  let pairs : Program _ (List
      (List (Fin d) × Fin d)) In
      (listBitEncoding E) :=
    retainedWordRow (Program.identity E) |>.comp
      (group.fanout remaining)
  let member : Program _ Bool E
      boolBitEncoding := by
    let reversed := swapProduct R (F_caiChenAdjacentGroupRemovalProgram d)
    exact (classMemberProgram d).comp reversed
  let keep : Program _ Bool E
      boolBitEncoding :=
    (ofFiniteDomain boolBitEncoding
      boolBitEncoding Bool.not).comp member
  let survivors : Program _
      (List (List (Fin d) × Fin d)) In
      (listBitEncoding E) :=
    (filterFramedList keep).comp pairs
  exact (mapFramedList
    (projectSecond R (F_caiChenAdjacentGroupRemovalProgram d))).comp survivors

/-- The group removal program removes a group of values. -/
@[simp] theorem adjacentGroupRemoveProgram_run
    (d : ℕ) (remaining group : List (Fin d)) :
    (adjacentGroupRemoveProgram d).run
      (remaining, group) =
        remaining.filter
          (fun value => decide (value ∉ group)) := by
  simp only [adjacentGroupRemoveProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run, filterFramedList_run,
    mapFramedList_run, Program.identity_run,
    projectFirst_run, projectSecond_run]
  have hsecond :
      (projectSecond (Row_caiChenAdjacentGroupRemovalProgram d) (F_caiChenAdjacentGroupRemovalProgram d)).run =
        (Prod.snd : List (Fin d) × Fin d → Fin d) := by
    funext entry
    rfl
  rw [hsecond]
  have hkeep (entry : List (Fin d) × Fin d) :
      ((ofFiniteDomain boolBitEncoding
        boolBitEncoding Bool.not).comp
          ((classMemberProgram d).comp
            (swapProduct (Row_caiChenAdjacentGroupRemovalProgram d) (F_caiChenAdjacentGroupRemovalProgram d)))).run entry =
        decide (entry.2 ∉ entry.1) := by
    rcases entry with ⟨group, value⟩
    simp [classMemberProgram_run]
  have hkeepFun :
      ((ofFiniteDomain boolBitEncoding
        boolBitEncoding Bool.not).comp
          ((classMemberProgram d).comp
            (swapProduct (Row_caiChenAdjacentGroupRemovalProgram d) (F_caiChenAdjacentGroupRemovalProgram d)))).run =
        (fun entry => decide (entry.2 ∉ entry.1)) := by
    funext entry
    exact hkeep entry
  rw [hkeepFun]
  change
    (((remaining.map fun value => (group, value)).filter
      fun entry => decide (entry.2 ∉ entry.1)).map Prod.snd) =
        remaining.filter
          (fun value => decide (value ∉ group))
  induction remaining with
  | nil => rfl
  | cons value tail ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : decide (value ∉ group) = true
      · simp only [h, ↓reduceIte, List.map_cons, ih]
      · have hf : decide (value ∉ group) = false := by
          cases hv : decide (value ∉ group) <;>
            simp_all
        simp only [hf, Bool.false_eq_true,
          ↓reduceIte, ih]

/-- Removing a group containing the selected unhandled root strictly
decreases the physical remaining-list length. This is the fuel
invariant for the at-most-`d` group loop. -/
theorem adjacentGroupRemoveProgram_strict_of_root
    (d : ℕ) (remaining group : List (Fin d))
    (root : Fin d)
    (hrootRemaining : root ∈ remaining)
    (hrootGroup : root ∈ group) :
    ((adjacentGroupRemoveProgram d).run
      (remaining, group)).length < remaining.length := by
  rw [adjacentGroupRemoveProgram_run]
  have hle := List.length_filter_le
    (fun value : Fin d => decide (value ∉ group))
      remaining
  have hne :
      (remaining.filter
        (fun value => decide (value ∉ group))).length ≠
        remaining.length := by
    intro heq
    have hall :=
      (List.length_filter_eq_length_iff).mp heq
    have hroot := hall root hrootRemaining
    simp [hrootGroup] at hroot
  omega

end SymPlGH.Problem.CaiChen
