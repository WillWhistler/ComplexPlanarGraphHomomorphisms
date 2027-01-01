module

public import SymPlGH.Problem.CaiChen.CaiChenUnionPrefixAvailabilityProgram
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# A complete physical witness for a prefix in a union

The first successful constituent prefix-extension gives a complete
physical row in the union. Each constituent is represented by its
own supplied Mal'tsev frame; no union frame is an input to this
program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev Row_caiChenUnionPrefixWitnessProgram (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenUnionPrefixWitnessProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenUnionPrefixWitnessProgram d)
abbrev Markers_caiChenUnionPrefixWitnessProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenUnionPrefixWitnessProgram (d : ℕ) :=
  List Unit × List (List (Fin d))
abbrev CaiChenUnionPrefixWitnessProgram.StateEncoding (d : ℕ) :=
  prodBitEncoding Markers_caiChenUnionPrefixWitnessProgram (Rows_caiChenUnionPrefixWitnessProgram d)
open CaiChenUnionPrefixWitnessProgram
abbrev Input_caiChenUnionPrefixWitnessProgram (d : ℕ) :=
  prodBitEncoding (Row_caiChenUnionPrefixWitnessProgram d)
    (listBitEncoding (StateEncoding d))

/-- Return the first complete row in a constituent relation that
extends the requested physical prefix, if one exists. -/
noncomputable def unionPrefixWitnessProgram
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List (Fin d) × List (State_caiChenUnionPrefixWitnessProgram d))
      (Option (List (Fin d)))
      (Input_caiChenUnionPrefixWitnessProgram d) (optionBitEncoding (Row_caiChenUnionPrefixWitnessProgram d)) := by
  let R := Row_caiChenUnionPrefixWitnessProgram d
  let S := StateEncoding d
  let client : Program
      (List (Fin d) × State_caiChenUnionPrefixWitnessProgram d)
      (Option (List (Fin d)))
      (prodBitEncoding R S)
      (optionBitEncoding R) :=
    (prefixExtensionProgram d fallback operation).comp
      (swapProduct R S)
  let all : Program _
      (List (Option (List (Fin d))))
      (Input_caiChenUnionPrefixWitnessProgram d)
      (listBitEncoding (optionBitEncoding R)) :=
    retainedWordRow client
  let present : Program _ (List (List (Fin d)))
      (Input_caiChenUnionPrefixWitnessProgram d) (Rows_caiChenUnionPrefixWitnessProgram d) :=
    (compactOptionFramedList R []).comp all
  exact (selectOptionalFramedList R).comp
    ((constant (Input_caiChenUnionPrefixWitnessProgram d) natBitEncoding 0).fanout present)

/-- The witness program finds a state admitting the prefix. -/
@[simp] theorem unionPrefixWitnessProgram_run
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pre : List (Fin d))
    (states : List (State_caiChenUnionPrefixWitnessProgram d)) :
    (unionPrefixWitnessProgram d fallback operation).run
      (pre, states) =
        ((states.map fun state =>
          (prefixExtensionProgram d fallback
            operation).run (state, pre)).filterMap id).head? := by
  simp only [unionPrefixWitnessProgram,
    Program.comp_run, selectOptionalFramedList_run,
    Program.fanout_run,
    compactOptionFramedList_run, retainedWordRow_run,
    swapProduct_run]
  induction states with
  | nil => rfl
  | cons state rest ih =>
      cases hrun : (prefixExtensionProgram d fallback
        operation).run (state, pre) with
      | none => simpa [hrun] using ih
      | some row => simp [hrun]

/-- Every returned row is a full witness in one constituent and
has the requested physical prefix. The relation may vary with the
constituent state. -/
theorem unionPrefixWitnessProgram_sound
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionPrefixWitnessProgram d →
      (Fin n → Fin d) → Prop)
    (pre : List (Fin d))
    (typedTarget : Fin n → Fin d)
    (htyped : (List.ofFn typedTarget).take
      pre.length = pre)
    (states : List (State_caiChenUnionPrefixWitnessProgram d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (row : List (Fin d))
    (houtput :
      (unionPrefixWitnessProgram d fallback
        operation).run (pre, states) = some row) :
    row.length = n ∧
      (∃ state ∈ states,
        relation state
          (malTsevRowTuple fallback n row)) ∧
      row.take pre.length = pre := by
  rw [unionPrefixWitnessProgram_run] at houtput
  have hmember : row ∈
      (states.map fun state =>
        (prefixExtensionProgram d fallback
          operation).run (state, pre)).filterMap id :=
    List.mem_of_mem_head? (by
      simpa [Option.mem_def] using houtput)
  obtain ⟨candidate, hcandidate,
    hrow⟩ := List.mem_filterMap.mp hmember
  obtain ⟨state, hstate,
    rfl⟩ := List.mem_map.mp hcandidate
  obtain ⟨hlen, hrows, hpreserves,
    hframe⟩ := hstates state hstate
  have hrun : (prefixExtensionProgram d fallback
      operation).run (state, pre) = some row := by
    simpa using hrow
  obtain ⟨hlength, hrelation, hprefix⟩ :=
    prefixExtensionProgram_sound fallback
      operation hmalTsev (relation state)
      hpreserves state.1 hlen state.2 hrows
      hframe pre typedTarget htyped row hrun
  exact ⟨hlength, ⟨state, hstate,
    hrelation⟩, hprefix⟩

/-- A returned physical row exists exactly when one constituent
relation has an extension of the prefix. In particular, the empty
family and empty relations return `none`; arity zero is included. -/
theorem unionPrefixWitnessProgram_isSome_iff
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionPrefixWitnessProgram d →
      (Fin n → Fin d) → Prop)
    (pre : List (Fin d))
    (typedTarget : Fin n → Fin d)
    (htyped : (List.ofFn typedTarget).take
      pre.length = pre)
    (states : List (State_caiChenUnionPrefixWitnessProgram d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2)) :
    (∃ row : List (Fin d),
      (unionPrefixWitnessProgram d fallback
        operation).run (pre, states) = some row) ↔
      ∃ state ∈ states,
        ∃ tuple : Fin n → Fin d,
          relation state tuple ∧
          (List.ofFn tuple).take pre.length = pre := by
  constructor
  · rintro ⟨row, hrow⟩
    obtain ⟨hlength, ⟨state, hstate,
      hrelation⟩, hprefix⟩ :=
      unionPrefixWitnessProgram_sound fallback
        operation hmalTsev relation pre
        typedTarget htyped states hstates row hrow
    refine ⟨state, hstate,
      malTsevRowTuple fallback n row,
      hrelation, ?_⟩
    rw [malTsevRowTuple_ofFn fallback row
      hlength]
    exact hprefix
  · rintro ⟨state, hstate, tuple,
      hrelation, hprefix⟩
    obtain ⟨hlen, hrows, hpreserves,
      hframe⟩ := hstates state hstate
    obtain ⟨row, hrun⟩ :=
      prefixExtensionProgram_complete fallback
        operation hmalTsev (relation state)
        hpreserves state.1 hlen state.2 hrows
        hframe pre tuple hrelation hprefix
    have hmember : row ∈
        (states.map fun entry =>
          (prefixExtensionProgram d fallback
            operation).run (entry, pre)).filterMap id := by
      apply List.mem_filterMap.mpr
      refine ⟨some row, ?_, rfl⟩
      exact List.mem_map.mpr
        ⟨state, hstate, hrun⟩
    have hne := List.ne_nil_of_mem hmember
    cases hhead :
        ((states.map fun entry =>
          (prefixExtensionProgram d fallback
            operation).run (entry, pre)).filterMap id).head? with
    | none =>
        exact False.elim
          (hne (List.head?_eq_none_iff.mp hhead))
    | some selected =>
        exact ⟨selected, by
          simpa only [unionPrefixWitnessProgram_run]
            using hhead⟩

/-- The empty-prefix instance prints a base row for the union of
the supplied constituent relations whenever that union is nonempty. -/
noncomputable def unionBaseWitnessProgram
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List (State_caiChenUnionPrefixWitnessProgram d))
      (Option (List (Fin d)))
      (listBitEncoding (StateEncoding d))
      (optionBitEncoding (Row_caiChenUnionPrefixWitnessProgram d)) :=
  (unionPrefixWitnessProgram d fallback
    operation).comp
      ((constant (listBitEncoding (StateEncoding d))
        (Row_caiChenUnionPrefixWitnessProgram d) []).fanout
        (Program.identity
          (listBitEncoding (StateEncoding d))))

/-- The base witness program finds a witness for the empty prefix. -/
@[simp] theorem unionBaseWitnessProgram_run
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (states : List (State_caiChenUnionPrefixWitnessProgram d)) :
    (unionBaseWitnessProgram d fallback
      operation).run states =
      (unionPrefixWitnessProgram d fallback
        operation).run ([], states) := by
  rfl

end SymPlGH.Problem.CaiChen
