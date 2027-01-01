module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQueryProgram
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSelect
public import Mathlib.Tactic

/-!
# First crossing from reached to unreached numeric vertices

A directed-dart row records the vertex before and after every dart.
The physical scan retains the current reached row, filters numbered
darts by a crossing predicate, and selects the first surviving item.
Malformed parallel rows remain ordinary total program inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericPrimalFirstCrossingProgram.N := natBitEncoding
open NumericPrimalFirstCrossingProgram
abbrev NumericPrimalFirstCrossingProgram.LN := listBitEncoding N
abbrev NumericPrimalFirstCrossingProgram.Edge := prodBitEncoding N N
abbrev NumericPrimalFirstCrossingProgram.Edges := listBitEncoding Edge
abbrev NumericPrimalFirstCrossingProgram.Indexed := prodBitEncoding N Edge
abbrev NumericPrimalFirstCrossingProgram.IndexedList := listBitEncoding Indexed
abbrev NumericPrimalFirstCrossingProgram.Input := prodBitEncoding Edges LN
abbrev NumericPrimalFirstCrossingProgram.Client := prodBitEncoding Input Indexed

/-- A directed vertex crossing leaves the reached set at the second
endpoint. -/
def numericPrimalCrosses
    (reached : List ℕ) (endpoints : ℕ × ℕ) : Bool :=
  decide (endpoints.1 ∈ reached) &&
    !decide (endpoints.2 ∈ reached)

/-- One source-paid crossing test on a numbered directed dart. -/
noncomputable def numericPrimalCrossingClientProgram :
    Program (((List (ℕ × ℕ)) × List ℕ) ×
      (ℕ × (ℕ × ℕ))) Bool Client boolBitEncoding := by
  let input : Program _ _ Client Input :=
    projectFirst Input Indexed
  let reached : Program _ _ Client LN :=
    (projectSecond Edges LN).comp input
  let indexed : Program _ _ Client Indexed :=
    projectSecond Input Indexed
  let endpoints : Program _ _ Client Edge :=
    (projectSecond N Edge).comp indexed
  let before : Program _ _ Client N :=
    (projectFirst N N).comp endpoints
  let after : Program _ _ Client N :=
    (projectSecond N N).comp endpoints
  let beforeSeen := numericRowMemberProgram.comp
    (before.fanout reached)
  let afterSeen := numericRowMemberProgram.comp
    (after.fanout reached)
  let afterNew :=
    (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp
      afterSeen
  exact andBoolProgram.comp (beforeSeen.fanout afterNew)

/-- `numericPrimalCrossingClientProgram` computes `numericPrimalCrosses`. -/
@[simp] theorem numericPrimalCrossingClientProgram_run
    (endpoints : List (ℕ × ℕ))
    (reached : List ℕ) (index : ℕ)
    (edge : ℕ × ℕ) :
    numericPrimalCrossingClientProgram.run
      ((endpoints, reached), (index, edge)) =
        numericPrimalCrosses reached edge := by
  simp [numericPrimalCrossingClientProgram,
    numericPrimalCrosses]

/-- Scan the complete physical endpoint row for the least-numbered
dart crossing from the reached vertices to a new vertex. -/
noncomputable def numericPrimalFirstCrossingProgram :
    Program (List (ℕ × ℕ) × List ℕ)
      (Option (ℕ × (ℕ × ℕ))) Input
      (optionBitEncoding Indexed) := by
  let endpoints : Program _ _ Input Edges :=
    projectFirst Edges LN
  let indexed : Program _ _ Input IndexedList :=
    (enumerateFramedList Edge).comp endpoints
  let filtered := retainedFramedFilter Input Indexed
    indexed numericPrimalCrossingClientProgram
  let zero : Program _ _ Input N := constant Input N 0
  exact (selectOptionalFramedList Indexed).comp
    (zero.fanout filtered)

/-- The first crossing program finds the first edge leaving the reached set. -/
@[simp] theorem numericPrimalFirstCrossingProgram_run
    (endpoints : List (ℕ × ℕ)) (reached : List ℕ) :
    numericPrimalFirstCrossingProgram.run
      (endpoints, reached) =
      ((endpoints.mapIdx fun index edge => (index, edge)).filter
        (fun item => numericPrimalCrosses reached item.2))[0]? := by
  simp [numericPrimalFirstCrossingProgram,
    List.mapIdx_eq_ofFn]
  congr 1
  apply List.filter_congr
  intro item _
  exact numericPrimalCrossingClientProgram_run
    endpoints reached item.1 item.2

/-- A successful scan returns an actual physical row entry. Its first
vertex is reached and its second vertex is new. -/
theorem numericPrimalFirstCrossingProgram_some
    (endpoints : List (ℕ × ℕ)) (reached : List ℕ)
    (index : ℕ) (edge : ℕ × ℕ)
    (hfound : numericPrimalFirstCrossingProgram.run
      (endpoints, reached) = some (index, edge)) :
    index < endpoints.length ∧
      endpoints[index]?.getD (0, 0) = edge ∧
      edge.1 ∈ reached ∧ edge.2 ∉ reached := by
  rw [numericPrimalFirstCrossingProgram_run] at hfound
  have hmem := List.mem_of_getElem? hfound
  obtain ⟨hindexed, hcross⟩ := List.mem_filter.mp hmem
  rw [List.mapIdx_eq_ofFn, List.mem_ofFn] at hindexed
  obtain ⟨dart, hdart⟩ := hindexed
  have hindex : index = dart.val := by
    exact congrArg Prod.fst hdart.symm
  have hedge : edge = endpoints[dart.val] := by
    exact congrArg Prod.snd hdart.symm
  subst index
  subst edge
  simp only [numericPrimalCrosses, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hcross
  refine ⟨dart.isLt, ?_, hcross.1,
    of_decide_eq_false hcross.2⟩
  simp

end SymPlGH.Bridge
