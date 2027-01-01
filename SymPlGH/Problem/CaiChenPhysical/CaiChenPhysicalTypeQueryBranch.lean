module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPrefixQueryProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Physical branch tags for recursive Cai–Chen type discovery

The recursive controller must distinguish a cache hit from a miss and a
terminal prefix from a nonterminal one. These decisions read the encoded
cache-query option tag and compare two physically encoded list lengths.
Both decisions are standard-TM2 programs over the same supplied context,
Mal'tsev frame, prefix, and partial cache as the exact query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeQueryBranch (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeQueryBranch (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeQueryBranch d)
abbrev Rows_caiChenPhysicalTypeQueryBranch (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeQueryBranch d)
abbrev CaiChenPhysicalTypeQueryBranch.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeQueryBranch d)
open CaiChenPhysicalTypeQueryBranch
abbrev Markers_caiChenPhysicalTypeQueryBranch := listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalTypeQueryBranch (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeQueryBranch (Rows_caiChenPhysicalTypeQueryBranch d)
abbrev CaiChenPhysicalTypeQueryBranch.Request (d : ℕ) := prodBitEncoding (State_caiChenPhysicalTypeQueryBranch d) (Row_caiChenPhysicalTypeQueryBranch d)
abbrev Input_caiChenPhysicalTypeQueryBranch {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev Query_caiChenPhysicalTypeQueryBranch (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPhysicalTypeQueryBranch d))
    (optionBitEncoding (Row_caiChenPhysicalTypeQueryBranch d))
abbrev CaiChenPhysicalTypeQueryBranch.Tags :=
  prodBitEncoding boolBitEncoding boolBitEncoding
abbrev Output_caiChenPhysicalTypeQueryBranch (d : ℕ) :=
  prodBitEncoding (Query_caiChenPhysicalTypeQueryBranch d) Tags

/-- Return the optional complete extension and cached type, together
with the physical hit and terminal-prefix decisions. The cache may be
partial; no completeness or correctness premise is hidden in the program. -/
noncomputable def physicalTypeQueryBranchProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d))))
      ((Option (List (Fin d)) ×
          Option (List (Fin d))) ×
        (Bool × Bool))
      (Input_caiChenPhysicalTypeQueryBranch contextEncoding d) (Output_caiChenPhysicalTypeQueryBranch d) := by
  let In := Input_caiChenPhysicalTypeQueryBranch contextEncoding d
  let contextRequest : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In
      (prodBitEncoding contextEncoding
        (Request d)) :=
    projectFirst
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)
  let request : Program _
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))
      In (Request d) :=
    (projectSecond contextEncoding
      (Request d)).comp contextRequest
  let state : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPhysicalTypeQueryBranch d) :=
    (projectFirst (State_caiChenPhysicalTypeQueryBranch d) (Row_caiChenPhysicalTypeQueryBranch d)).comp request
  let markers : Program _ (List Unit) In Markers_caiChenPhysicalTypeQueryBranch :=
    (projectFirst Markers_caiChenPhysicalTypeQueryBranch (Rows_caiChenPhysicalTypeQueryBranch d)).comp state
  let pre : Program _ (List (Fin d)) In (Row_caiChenPhysicalTypeQueryBranch d) :=
    (projectSecond (State_caiChenPhysicalTypeQueryBranch d) (Row_caiChenPhysicalTypeQueryBranch d)).comp request
  let lengths : Program _ (ℕ × ℕ) In
      (prodBitEncoding natBitEncoding natBitEncoding) :=
    ((lengthFramedList (F_caiChenPhysicalTypeQueryBranch d)).comp pre).fanout
      ((lengthFramedList unitBitEncoding).comp markers)
  let terminal : Program _ Bool In
      boolBitEncoding :=
    equal.comp lengths
  let query : Program _
      (Option (List (Fin d)) ×
        Option (List (Fin d)))
      In (Query_caiChenPhysicalTypeQueryBranch d) :=
    completedPrefixTypeQueryProgram
      contextEncoding d default operation
      arity support label oracle
  let cached : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenPhysicalTypeQueryBranch d)) :=
    (projectSecond
      (optionBitEncoding (Row_caiChenPhysicalTypeQueryBranch d))
      (optionBitEncoding (Row_caiChenPhysicalTypeQueryBranch d))).comp query
  let hit : Program _ Bool In boolBitEncoding :=
    (optionIsSome (Row_caiChenPhysicalTypeQueryBranch d)).comp cached
  exact query.fanout (hit.fanout terminal)

/-- The type query branch program returns the prefix type query together with whether it found an
    answer and whether the prefix has full length. -/
@[simp] theorem physicalTypeQueryBranchProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d)))) :
    (physicalTypeQueryBranchProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)), cache) =
      let query :=
        (completedPrefixTypeQueryProgram
          contextEncoding d default operation
          arity support label oracle).run
            ((context, ((markers, rows), pre)), cache)
      (query,
        (query.2.isSome,
          decide (pre.length = markers.length))) := by
  simp [physicalTypeQueryBranchProgram]

/-- The hit bit is exactly the presence tag of the cached type row. -/
theorem physicalTypeQueryBranchProgram_hit_iff
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (input :
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d))))) :
    ((physicalTypeQueryBranchProgram
      contextEncoding d default operation
      arity support label oracle).run input).2.1 =
      true ↔
    ∃ typeRow : List (Fin d),
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run input).2 =
          some typeRow := by
  rcases input with ⟨⟨context, ⟨⟨markers, rows⟩, pre⟩⟩, cache⟩
  rw [physicalTypeQueryBranchProgram_run]
  let query :=
    (completedPrefixTypeQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)), cache)
  change query.2.isSome = true ↔
    ∃ typeRow, query.2 = some typeRow
  cases h : query.2 with
  | none => simp
  | some row => simp

/-- Under the frame's physical arity promise, the terminal bit
tests exactly whether the prefix has full length. -/
theorem physicalTypeQueryBranchProgram_terminal_iff
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d)))) :
    ((physicalTypeQueryBranchProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)), cache)).2.2 =
          true ↔ pre.length = arity context := by
  rw [physicalTypeQueryBranchProgram_run, hlen]
  simp

end SymPlGH.Problem.CaiChen
