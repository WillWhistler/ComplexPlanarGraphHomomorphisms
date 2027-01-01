module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintScheduleProgram
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Conditional
public import Mathlib.Tactic

/-!
# Canonical global route row for one public CSP scope

The first-occurrence distinct scope is placed first, followed by all
unmentioned global variable IDs in increasing order. The writer reads
the actual public constraint word and a unary global width. Its output
is a complete permutation row whenever the public scope is in range.
It does not use a supplied route table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_paletteActualPublicScopeRouteRow := natBitEncoding
abbrev L_paletteActualPublicScopeRouteRow := listBitEncoding N_paletteActualPublicScopeRouteRow
abbrev U_paletteActualPublicScopeRouteRow := unaryNatBitEncoding
abbrev PaletteActualPublicScopeRouteRow.I := prodBitEncoding RawConstraint.bitEncoding U_paletteActualPublicScopeRouteRow
open PaletteActualPublicScopeRouteRow

/-- Distinct public variables first, then unused global IDs. -/
noncomputable def publicScopeRouteRow
    (item : RawConstraint) (variableCount : ℕ) : List ℕ :=
  item.firstScope ++
    (List.range variableCount).filter (· ∉ item.firstScope)

/-- A source-paid standard TM2 writes the full route row. Its length
is `variableCount` when all public variable IDs are in range. -/
noncomputable def publicScopeRouteRowProgram :
    Program (RawConstraint × ℕ) (List ℕ) I L_paletteActualPublicScopeRouteRow := by
  let item : Program _ _ I RawConstraint.bitEncoding :=
    projectFirst RawConstraint.bitEncoding U_paletteActualPublicScopeRouteRow
  let count : Program _ _ I U_paletteActualPublicScopeRouteRow :=
    projectSecond RawConstraint.bitEncoding U_paletteActualPublicScopeRouteRow
  let first := RawConstraint.firstScopeProgram.comp item
  let range := unaryRange.comp count
  let entryEncoding := prodBitEncoding L_paletteActualPublicScopeRouteRow N_paletteActualPublicScopeRouteRow
  let scope : Program (List ℕ × ℕ) (List ℕ) entryEncoding L_paletteActualPublicScopeRouteRow :=
    projectFirst L_paletteActualPublicScopeRouteRow N_paletteActualPublicScopeRouteRow
  let value : Program (List ℕ × ℕ) ℕ entryEncoding N_paletteActualPublicScopeRouteRow :=
    projectSecond L_paletteActualPublicScopeRouteRow N_paletteActualPublicScopeRouteRow
  let position := (firstIndexFramedList N_paletteActualPublicScopeRouteRow).comp
    (value.fanout scope)
  let size := (lengthFramedList N_paletteActualPublicScopeRouteRow).comp scope
  let absent := (ofFiniteDomain boolBitEncoding boolBitEncoding
    Bool.not).comp (lessThan.comp (position.fanout size))
  let singleton := (singletonFramedList N_paletteActualPublicScopeRouteRow).comp value
  let empty := constant entryEncoding L_paletteActualPublicScopeRouteRow []
  let selected := (selectByBool L_paletteActualPublicScopeRouteRow).comp
    (absent.fanout (singleton.fanout empty))
  let remaining := (flattenFramedList N_paletteActualPublicScopeRouteRow).comp
    ((retainedWordRow selected).comp (first.fanout range))
  exact (appendFramedList N_paletteActualPublicScopeRouteRow).comp (first.fanout remaining)

/-- `publicScopeRouteRowProgram` computes `publicScopeRouteRow`. -/
@[simp] theorem publicScopeRouteRowProgram_run
    (item : RawConstraint) (variableCount : ℕ) :
    publicScopeRouteRowProgram.run (item, variableCount) =
      publicScopeRouteRow item variableCount := by
  simp only [publicScopeRouteRowProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    RawConstraint.firstScopeProgram_run, unaryRange_run,
    appendFramedList_run, flattenFramedList_run,
    retainedWordRow_run, selectByBool_run,
    ofFiniteDomain_run, firstIndexFramedList_run,
    lengthFramedList_run, lessThan_run,
    singletonFramedList_run, constant_run]
  unfold publicScopeRouteRow
  congr 1
  induction List.range variableCount with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.map_cons, List.flatten_cons]
      simp only [List.filter_cons]
      by_cases h : value ∈ item.firstScope
      · simpa [h, List.idxOf_lt_length_iff] using ih
      · simpa [h, List.idxOf_lt_length_iff] using ih

/-- For a legal scope the printed row is a duplicate-free listing of
every global variable ID, including isolated variables. -/
theorem publicScopeRouteRow_nodup
    (item : RawConstraint) (variableCount : ℕ) :
    (publicScopeRouteRow item variableCount).Nodup := by
  unfold publicScopeRouteRow
  rw [List.nodup_append]
  refine ⟨item.firstScope_nodup,
    List.nodup_range.filter _, ?_⟩
  intro a ha b hb hab
  have hnot : b ∉ item.firstScope := by
    simpa using (List.mem_filter.mp hb).2
  exact hnot (hab ▸ ha)

/-- A value lies in the scope route row exactly when it is less than the number of variables. -/
theorem publicScopeRouteRow_mem_iff
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount)
    (value : ℕ) :
    value ∈ publicScopeRouteRow item variableCount ↔
      value < variableCount := by
  unfold publicScopeRouteRow
  simp only [List.mem_append, List.mem_filter,
    List.mem_range]
  constructor
  · rintro (hfirst | ⟨hvalue, _⟩)
    · exact hbound value ((item.mem_firstScope_iff value).mp hfirst)
    · exact hvalue
  · intro hvalue
    by_cases hfirst : value ∈ item.firstScope
    · exact Or.inl hfirst
    · exact Or.inr ⟨hvalue, by simpa using hfirst⟩

/-- No route table is supplied: legality of the public scope makes
the computed row have exactly the unary global width. -/
theorem publicScopeRouteRow_length
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount) :
    (publicScopeRouteRow item variableCount).length =
      variableCount := by
  classical
  have hset :
      (publicScopeRouteRow item variableCount).toFinset =
        (List.range variableCount).toFinset := by
    ext value
    simp only [List.mem_toFinset, List.mem_range]
    exact publicScopeRouteRow_mem_iff item variableCount hbound value
  have hfirst := List.toFinset_card_of_nodup
    (publicScopeRouteRow_nodup item variableCount)
  have hsecond := List.toFinset_card_of_nodup
    (List.nodup_range (n := variableCount))
  rw [hset] at hfirst
  simpa only [List.length_range] using hfirst.symm.trans hsecond

/-- The public distinct scope is literally the prefix of the printed
route row, so the corresponding permutation places its ports on
their original global variable IDs. -/
theorem publicScopeRouteRow_get_first
    (item : RawConstraint) (variableCount : ℕ)
    (position : Fin item.firstScope.length) :
    (publicScopeRouteRow item variableCount)[position.val]'(by
      unfold publicScopeRouteRow
      simp only [List.length_append]
      omega) = item.firstScope.get position := by
  unfold publicScopeRouteRow
  exact List.getElem_append_left position.isLt

/-- The machine's complete row is retyped to an actual permutation.
The source width is unary, and all proof fields disappear from the
encoded table. -/
noncomputable def publicScopeRoutePerm
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount) :
    Equiv.Perm (Fin variableCount) := by
  let row := publicScopeRouteRow item variableCount
  have hlength : row.length = variableCount :=
    publicScopeRouteRow_length item variableCount hbound
  let table : Fin variableCount → Fin variableCount := fun position =>
    ⟨row.get (Fin.cast hlength.symm position),
      (publicScopeRouteRow_mem_iff item variableCount hbound _).mp
        (List.get_mem row (Fin.cast hlength.symm position))⟩
  have hinj : Function.Injective table := by
    intro first second heq
    have hget : row.get (Fin.cast hlength.symm first) =
        row.get (Fin.cast hlength.symm second) :=
      congrArg Fin.val heq
    have hpositions :=
      (List.nodup_iff_injective_get.mp
        (publicScopeRouteRow_nodup item variableCount)) hget
    apply Fin.ext
    simpa only [Fin.val_cast] using
      congrArg (fun index : Fin row.length => index.val) hpositions
  exact Equiv.ofBijective table
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Canonical route positions place the public distinct scope on its
actual global variable IDs. This discharges the placement incidence
premise without an instance-supplied permutation. -/
theorem publicScopeRoutePerm_first
    (item : RawConstraint) (variableCount padding : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount)
    (hwidth : item.firstScope.length + padding = variableCount)
    (position : Fin item.firstScope.length) :
    publicScopeRoutePerm item variableCount hbound
        (Fin.cast hwidth (Fin.castAdd padding position)) =
      publicFirstVariable item variableCount hbound position := by
  apply Fin.ext
  change (publicScopeRouteRow item variableCount).get
      (Fin.cast
        (publicScopeRouteRow_length item variableCount hbound).symm
        (Fin.cast hwidth (Fin.castAdd padding position))) =
      item.firstScope.get position
  exact publicScopeRouteRow_get_first item variableCount position

end SymPlGH.Bridge
