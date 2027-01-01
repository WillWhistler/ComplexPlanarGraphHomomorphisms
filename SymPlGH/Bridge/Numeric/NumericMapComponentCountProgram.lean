module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityCorrect
public import SymPlGH.Bridge.Numeric.NumericReachableMinimumProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid component count of a numbered finite map

Every physical rotation-table entry drives one bounded reachability
query. A framed minimum test marks exactly the least dart of each
rotation/pairing component. The count uses only standard TM2 programs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericMapComponentCountProgram := natBitEncoding
abbrev NumericMapComponentCountProgram.LN := listBitEncoding N_numericMapComponentCountProgram
open NumericMapComponentCountProgram
abbrev NumericMapComponentCountProgram.Tables := prodBitEncoding LN LN
abbrev NumericMapComponentCountProgram.Request := prodBitEncoding Tables N_numericMapComponentCountProgram
abbrev NumericMapComponentCountProgram.Indexed := prodBitEncoding N_numericMapComponentCountProgram N_numericMapComponentCountProgram
abbrev NumericMapComponentCountProgram.Client := prodBitEncoding Tables Indexed
abbrev Flag_numericMapComponentCountProgram := prodBitEncoding N_numericMapComponentCountProgram boolBitEncoding

private theorem foldl_min_le_of_mem
    (seed : ℕ) (values : List ℕ) (value : ℕ)
    (hmem : value ∈ values) :
    values.foldl min seed ≤ value := by
  induction values generalizing seed with
  | nil => simp at hmem
  | cons head rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hle := numericMinimumPrefix_le (min seed value) rest
        simpa only [stateAfter, numericMinimumStep] using
          hle.trans (min_le_right seed value)
      · exact ih (min seed head) hrest

private theorem foldl_min_eq_seed_iff
    (seed : ℕ) (values : List ℕ) :
    values.foldl min seed = seed ↔
      ∀ value ∈ values, seed ≤ value := by
  induction values with
  | nil => simp
  | cons head rest ih =>
      constructor
      · intro h value hmem
        exact h ▸ foldl_min_le_of_mem seed (head :: rest) value hmem
      · intro h
        have hhead : min seed head = seed :=
          min_eq_left (h head (List.mem_cons_self))
        simpa [hhead] using
          (ih.mpr (fun value hmem =>
            h value (List.mem_cons_of_mem head hmem)))

/-- The physical minimum-reachability test at one numeric dart. -/
noncomputable def numericMapComponentMinimumProgram :
    Program ((List ℕ × List ℕ) × ℕ) Bool
      Request boolBitEncoding := by
  let start : Program _ ℕ Request N_numericMapComponentCountProgram := projectSecond Tables N_numericMapComponentCountProgram
  let reached := numericMapReachabilityProgram
  let minimum := numericReachedMinimumProgram.comp
    (start.fanout reached)
  exact equal.comp (minimum.fanout start)

/-- The component minimum test checks that a dart is the minimum of its component. -/
@[simp] theorem numericMapComponentMinimumProgram_run
    (tables : List ℕ × List ℕ) (start : ℕ) :
    numericMapComponentMinimumProgram.run (tables, start) =
      decide ((numericMapReachabilityProgram.run
        (tables, start)).foldl min start = start) := by
  simp [numericMapComponentMinimumProgram]

/-- On genuine finite map tables, the minimum test is exactly the
proof-side component-minimum predicate. -/
theorem numericMapComponentMinimumProgram_mapCode
    (code : MapCode) (dart : Fin code.dartCount) :
    numericMapComponentMinimumProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), dart.val) = true ↔
      code.IsComponentMinimum dart := by
  rw [numericMapComponentMinimumProgram_run,
    decide_eq_true_eq, foldl_min_eq_seed_iff]
  have hvalid :
      ∀ value ∈ numericMapReachabilityProgram.run
          ((numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing), dart.val),
        value < code.dartCount := by
    rw [numericMapReachabilityProgram_run,
      numericSuccessorTable_length]
    exact (numericMapReachRounds_mapCode
      code dart code.dartCount).2.1
  unfold MapCode.IsComponentMinimum
  constructor
  · intro h value hreach
    exact h value.val
      ((numericMapReachabilityProgram_mapCode_mem
        code dart value).mpr hreach)
  · intro h value hmem
    exact h ⟨value, hvalid value hmem⟩
      ((numericMapReachabilityProgram_mapCode_mem
        code dart ⟨value, hvalid value hmem⟩).mp hmem)

/-- Retain each physical dart index alongside its component-minimum
flag, so filtered length counts distinct darts rather than Boolean
values. -/
noncomputable def numericMapComponentFlagCellProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) (ℕ × Bool)
      Client Flag_numericMapComponentCountProgram := by
  let tables : Program _ (List ℕ × List ℕ) Client Tables :=
    projectFirst Tables Indexed
  let indexed : Program _ (ℕ × ℕ) Client Indexed :=
    projectSecond Tables Indexed
  let dart : Program _ ℕ Client N_numericMapComponentCountProgram :=
    (projectFirst N_numericMapComponentCountProgram N_numericMapComponentCountProgram).comp indexed
  exact dart.fanout
    (numericMapComponentMinimumProgram.comp (tables.fanout dart))

/-- The flag cell program pairs a dart with its minimum test. -/
@[simp] theorem numericMapComponentFlagCellProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericMapComponentFlagCellProgram.run
        (tables, (dart, value)) =
      (dart, numericMapComponentMinimumProgram.run (tables, dart)) := rfl

/-- Source-paid count of all component-minimum darts in two complete
numeric map successor tables. -/
noncomputable def numericMapComponentCountProgram :
    Program (List ℕ × List ℕ) ℕ Tables N_numericMapComponentCountProgram := by
  let rotation : Program _ (List ℕ) Tables LN :=
    projectFirst LN LN
  let indexed := (enumerateFramedList N_numericMapComponentCountProgram).comp rotation
  let flagged := (retainedWordRow
    numericMapComponentFlagCellProgram).comp
      ((Program.identity Tables).fanout indexed)
  let selected := (filterFramedList
    (projectSecond N_numericMapComponentCountProgram boolBitEncoding)).comp flagged
  exact (lengthFramedList Flag_numericMapComponentCountProgram).comp selected

/-- The component count program counts the components of a numeric map. -/
theorem numericMapComponentCountProgram_run
    (tables : List ℕ × List ℕ) :
    numericMapComponentCountProgram.run tables =
      ((tables.1.mapIdx fun dart _ =>
        (dart, numericMapComponentMinimumProgram.run
          (tables, dart))).filter Prod.snd).length := by
  simp [numericMapComponentCountProgram,
    retainedWordRow_run, lengthFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- The source-paid count on the two successor tables of a finite map
is exactly its component count, including the empty map. -/
theorem numericMapComponentCountProgram_mapCode
    (code : MapCode) :
    numericMapComponentCountProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) =
      code.componentCount := by
  rw [numericMapComponentCountProgram_run]
  have hrow :
      (numericSuccessorTable code.rotation).mapIdx
          (fun dart _ =>
            (dart, numericMapComponentMinimumProgram.run
              ((numericSuccessorTable code.rotation,
                numericSuccessorTable code.pairing), dart))) =
        (List.finRange code.dartCount).map fun dart =>
          (dart.val, numericMapComponentMinimumProgram.run
            ((numericSuccessorTable code.rotation,
              numericSuccessorTable code.pairing), dart.val)) := by
    rw [List.mapIdx_eq_ofFn, numericSuccessorTable_length,
      List.ofFn_eq_map]
  rw [hrow, List.filter_map, List.length_map]
  have hflag (dart : Fin code.dartCount) :
      numericMapComponentMinimumProgram.run
          ((numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing), dart.val) =
        decide (code.IsComponentMinimum dart) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      numericMapComponentMinimumProgram_mapCode code dart
  simp only [Function.comp_def, hflag]
  let selected := (List.finRange code.dartCount).filter
    (fun dart => decide (code.IsComponentMinimum dart))
  have hnodup : selected.Nodup :=
    (List.nodup_finRange code.dartCount).filter _
  calc
    selected.length = selected.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ = code.componentCount := by
      simp [selected, MapCode.componentCount,
        List.toFinset_filter]

end SymPlGH.Bridge
