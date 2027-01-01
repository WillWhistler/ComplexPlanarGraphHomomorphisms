module

public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid bounded adjacent paths

The two endpoint numbers may be large, but the output is drawn only from
indices of a supplied framed list. The program emits those indices lying
inside the requested interval using the standard indexed-row TM2, then
reverses and joins the two paths.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev PermutationTablePath.endpointEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding
open PermutationTablePath

abbrev pathInputEncoding :=
  prodBitEncoding endpointEncoding (listBitEncoding natBitEncoding)

private theorem flatten_map_if_eq_filter
    {α β : Type} (values : List α) (f : α → β)
    (predicate : β → Prop) [DecidablePred predicate] :
    (values.map fun value =>
      if predicate (f value) then [f value] else []).flatten =
      (values.map f).filter (fun value => decide (predicate value)) := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      by_cases h : predicate (f value) <;> simp [h, ih]

private theorem decide_and_bool (a b : Prop)
    [Decidable a] [Decidable b] :
    decide (a ∧ b) = (decide a && decide b) := by
  cases ha : decide a <;> cases hb : decide b <;> simp_all

/-- Select framed indices in `[lower, upper)` or `(lower, upper)`.
The outer traversal is paid for by physical input frames. -/
noncomputable def boundedTableIndices (strictLower : Bool) :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      pathInputEncoding (listBitEncoding natBitEncoding) := by
  let indexedEncoding := prodBitEncoding natBitEncoding natBitEncoding
  let clientInputEncoding :=
    prodBitEncoding endpointEncoding indexedEncoding
  let retained :=
    projectFirst endpointEncoding indexedEncoding
  let indexed :=
    projectSecond endpointEncoding indexedEncoding
  let lower :=
    (projectFirst natBitEncoding natBitEncoding).comp retained
  let upper :=
    (projectSecond natBitEncoding natBitEncoding).comp retained
  let current :=
    (projectFirst natBitEncoding natBitEncoding).comp indexed
  let lowerOK : Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      clientInputEncoding boolBitEncoding :=
    if strictLower then
      lessThan.comp (lower.fanout current)
    else
      (ofFiniteDomain boolBitEncoding boolBitEncoding not).comp
        (lessThan.comp (current.fanout lower))
  let upperOK := lessThan.comp (current.fanout upper)
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun flags : Bool × Bool => flags.1 && flags.2)
  let predicate := both.comp (lowerOK.fanout upperOK)
  let singleton := (singletonFramedList natBitEncoding).comp current
  let empty := constant clientInputEncoding
    (listBitEncoding natBitEncoding) ([] : List ℕ)
  let client := (selectByBool (listBitEncoding natBitEncoding)).comp
    (predicate.fanout (singleton.fanout empty))
  exact (flattenFramedList natBitEncoding).comp
    (indexedRetainedWordRow client)

/-- The program lists the table indices strictly or weakly above the lower end, as requested, and
    below the upper end. -/
theorem boundedTableIndices_run (strictLower : Bool)
    (lower upper : ℕ) (table : List ℕ) :
    (boundedTableIndices strictLower).run ((lower, upper), table) =
      (List.range table.length).filter
        (fun index =>
          (if strictLower then lower < index else lower ≤ index) ∧
            index < upper) := by
  cases strictLower <;>
    simp [boundedTableIndices, List.mapIdx_eq_ofFn,
      List.ofFn_eq_map]
  · simpa only [List.map_coe_finRange_eq_range, decide_and_bool] using
      (flatten_map_if_eq_filter (List.finRange table.length)
        Fin.val (fun index => lower ≤ index ∧ index < upper))
  · simpa only [List.map_coe_finRange_eq_range, decide_and_bool] using
      (flatten_map_if_eq_filter (List.finRange table.length)
        Fin.val (fun index => lower < index ∧ index < upper))

/-- A bounded path with the same palindrome order as the recursive
adjacent-word construction: descend from `upper-1` to `lower`, then
ascend from `lower+1` to `upper-1`. -/
noncomputable def boundedTableSwapPath :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      pathInputEncoding (listBitEncoding natBitEncoding) :=
  (appendFramedList natBitEncoding).comp
    (((reverseFramedList natBitEncoding).comp
        (boundedTableIndices false)).fanout
      (boundedTableIndices true))

/-- The program lists the indices of the interval downwards and then upwards, forming the adjacent
    swap path. -/
theorem boundedTableSwapPath_run
    (lower upper : ℕ) (table : List ℕ) :
    boundedTableSwapPath.run ((lower, upper), table) =
      ((List.range table.length).filter
        (fun index => lower ≤ index ∧ index < upper)).reverse ++
      (List.range table.length).filter
        (fun index => lower < index ∧ index < upper) := by
  simp [boundedTableSwapPath, boundedTableIndices_run]

/-- Sort a pair of binary endpoints by one canonical comparison. -/
noncomputable def orderTableEndpoints :
    Program (ℕ × ℕ) (ℕ × ℕ)
      endpointEncoding endpointEncoding :=
  (selectByBool endpointEncoding).comp
    (lessThan.fanout
      ((Program.identity endpointEncoding).fanout
        (swapProduct natBitEncoding natBitEncoding)))

/-- The program orders two endpoints increasingly. -/
@[simp] theorem orderTableEndpoints_run (first second : ℕ) :
    orderTableEndpoints.run (first, second) =
      if first < second then (first, second) else (second, first) := by
  simp [orderTableEndpoints]

/-- The source-paid adjacent transposition path for endpoints in either
order. For endpoints outside the framed table it remains a total,
truncated list function. -/
noncomputable def tableTranspositionPath :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      pathInputEncoding (listBitEncoding natBitEncoding) :=
  boundedTableSwapPath.comp
    (orderTableEndpoints.mapFirst (listBitEncoding natBitEncoding))

/-- The program lists the table indices inside the interval between the two endpoints, as the
    adjacent path realising their transposition. -/
theorem tableTranspositionPath_run
    (first second : ℕ) (table : List ℕ) :
    tableTranspositionPath.run ((first, second), table) =
      let lower := min first second
      let upper := max first second
      ((List.range table.length).filter
        (fun index => lower ≤ index ∧ index < upper)).reverse ++
      (List.range table.length).filter
        (fun index => lower < index ∧ index < upper) := by
  simp only [tableTranspositionPath, Program.comp_run,
    Program.mapFirst_run, orderTableEndpoints_run]
  split_ifs with h
  · rw [boundedTableSwapPath_run]
    simp only [min_eq_left h.le, max_eq_right h.le]
  · have hle : second ≤ first := Nat.le_of_not_gt h
    rw [boundedTableSwapPath_run]
    simp only [min_eq_right hle, max_eq_left hle]

/-- The transposition path has length at most twice the table length. -/
theorem tableTranspositionPath_length_le
    (first second : ℕ) (table : List ℕ) :
    (tableTranspositionPath.run ((first, second), table)).length ≤
      2 * table.length := by
  rw [tableTranspositionPath_run]
  dsimp only
  simp only [List.length_append, List.length_reverse]
  have hclosed := List.length_filter_le
    (fun index => min first second ≤ index ∧
      index < max first second) (List.range table.length)
  have hopen := List.length_filter_le
    (fun index => min first second < index ∧
      index < max first second) (List.range table.length)
  simp only [List.length_range] at hclosed hopen
  omega

/-- Every slot on the transposition path is an index of the table. -/
theorem tableTranspositionPath_mem_lt
    (first second : ℕ) (table : List ℕ)
    {slot : ℕ}
    (hslot : slot ∈ tableTranspositionPath.run
      ((first, second), table)) :
    slot < table.length := by
  rw [tableTranspositionPath_run] at hslot
  dsimp only at hslot
  rcases List.mem_append.mp hslot with hleft | hright
  · have hfilter := List.mem_reverse.mp hleft
    exact List.mem_range.mp (List.mem_of_mem_filter hfilter)
  · exact List.mem_range.mp (List.mem_of_mem_filter hright)

end SymPlGH.Complexity.Structured
