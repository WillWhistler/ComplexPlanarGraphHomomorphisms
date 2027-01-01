module

public import SymPlGH.Problem.CaiChen.CaiChenPinnedFrameNextProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge

/-!
# A source-paid complete extension of a supported prefix

The input prefix is a physical list. We enumerate its consecutive
pin positions from those physical entries, apply the source-paid
Mal'tsev frame pin fold, and select the first resulting full row.
The result is optional because an arbitrary input prefix need not
extend a supported tuple. The row has no hidden choice or oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenPrefixExtensionProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPrefixExtensionProgram (d : ℕ) := listBitEncoding (F_caiChenPrefixExtensionProgram d)
abbrev Rows_caiChenPrefixExtensionProgram (d : ℕ) := listBitEncoding (Row_caiChenPrefixExtensionProgram d)
abbrev Markers_caiChenPrefixExtensionProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenPrefixExtensionProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenPrefixExtensionProgram (Rows_caiChenPrefixExtensionProgram d)
abbrev Input_caiChenPrefixExtensionProgram (d : ℕ) :=
  prodBitEncoding (State_caiChenPrefixExtensionProgram d) (Row_caiChenPrefixExtensionProgram d)
abbrev Pin_caiChenPrefixExtensionProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (F_caiChenPrefixExtensionProgram d)
abbrev CaiChenPrefixExtensionProgram.Pins (d : ℕ) :=
  listBitEncoding (Pin_caiChenPrefixExtensionProgram d)
open CaiChenPrefixExtensionProgram

/-- Construct a pinned frame from a physical prefix and return its
first row if one exists. All looping is driven by encoded lists. -/
noncomputable def prefixExtensionProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))
      (Option (List (Fin d)))
      (Input_caiChenPrefixExtensionProgram d) (optionBitEncoding (Row_caiChenPrefixExtensionProgram d)) := by
  let In := Input_caiChenPrefixExtensionProgram d
  let state : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPrefixExtensionProgram d) :=
    projectFirst (State_caiChenPrefixExtensionProgram d) (Row_caiChenPrefixExtensionProgram d)
  let pre : Program _ (List (Fin d))
      In (Row_caiChenPrefixExtensionProgram d) :=
    projectSecond (State_caiChenPrefixExtensionProgram d) (Row_caiChenPrefixExtensionProgram d)
  let pins : Program _ (List (ℕ × Fin d))
      In (Pins d) :=
    (enumerateFramedList (F_caiChenPrefixExtensionProgram d)).comp pre
  let folded : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPrefixExtensionProgram d) :=
    (malTsevPrefixPinFoldProgram d default
      operation).comp (state.fanout pins)
  let rows : Program _ (List (List (Fin d)))
      In (Rows_caiChenPrefixExtensionProgram d) :=
    (projectSecond Markers_caiChenPrefixExtensionProgram (Rows_caiChenPrefixExtensionProgram d)).comp folded
  exact (selectOptionalFramedList (Row_caiChenPrefixExtensionProgram d)).comp
    ((constant In natBitEncoding 0).fanout rows)

/-- The prefix extension program extends a prefix by pinning. -/
@[simp] theorem prefixExtensionProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d)) :
    (prefixExtensionProgram d default operation).run
        ((markers, rows), pre) =
      ((malTsevPrefixPinFoldProgram d default
        operation).run
          ((markers, rows),
            pre.mapIdx fun index value =>
              (index, value))).2.head? := by
  simp [prefixExtensionProgram,
    List.head?_eq_getElem?]

/-- Enumeration commutes with taking a physical prefix, including
truncated prefixes longer than the source row. -/
private theorem mapIdx_take {α β : Type}
    (f : ℕ → α → β) (values : List α)
    (k : ℕ) :
    (values.take k).mapIdx f =
      (values.mapIdx f).take k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx,
    List.getElem?_take]
  split_ifs <;> simp

/-- Two complete rows agreeing on the first `k` coordinates have
identical physical `k`-prefixes. -/
theorem ofFn_take_eq_of_prefix
    {d n : ℕ} (first second : Fin n → Fin d)
    (k : ℕ)
    (hagrees : ∀ j : Fin n,
      j.val < k → first j = second j) :
    (List.ofFn first).take k =
      (List.ofFn second).take k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,
    List.getElem?_ofFn]
  by_cases hi : i < k
  · by_cases hin : i < n
    · simp [hi, hin, hagrees ⟨i, hin⟩ hi]
    · simp [hi, hin]
  · simp [hi]

/-- The physical prefix equality used by the machine is equivalent
to pointwise equality on the typed first `k` coordinates. -/
theorem ofFn_take_eq_iff_prefix_agrees
    {d n : ℕ} (first second : Fin n → Fin d)
    (k : ℕ) :
    (List.ofFn first).take k =
      (List.ofFn second).take k ↔
        ∀ j : Fin n,
          j.val < k → first j = second j := by
  constructor
  · intro htake j hj
    have hentry := congrArg
      (fun row : List (Fin d) => row[j.val]?)
        htake
    simpa [List.getElem?_take, hj,
      List.getElem?_ofFn, j.isLt]
      using hentry
  · exact ofFn_take_eq_of_prefix first second k

/-- The physical pin list is canonical whenever the supplied tuple
extends the physical prefix. This is a proof side condition; the
machine does not inspect or encode the tuple. -/
private theorem prefixPins_eq_canonical
    {d n : ℕ} (target : Fin n → Fin d)
    (pre : List (Fin d))
    (hpre : (List.ofFn target).take
      pre.length = pre) :
    pre.mapIdx (fun index value =>
      (index, value)) =
      ((List.ofFn target).mapIdx fun index value =>
        (index, value)).take pre.length := by
  rw [← mapIdx_take, hpre]

/-- The optional physical selector is sound. A selected row is a
complete tuple in the source relation, with precisely the requested
prefix. The `target` here merely witnesses that the requested physical
prefix has a typed length at most `n`; it need not be supported. -/
theorem prefixExtensionProgram_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin n → Fin d)
    (hpre : (List.ofFn target).take
      pre.length = pre)
    (row : List (Fin d))
    (houtput :
      (prefixExtensionProgram d default
        operation).run
          ((markers, rows), pre) = some row) :
    row.length = n ∧
      relation (malTsevRowTuple default n row) ∧
      row.take pre.length = pre := by
  have hk : pre.length ≤ n := by
    have hlen' := congrArg List.length hpre
    simp at hlen'
    omega
  have hpins := prefixPins_eq_canonical
    target pre hpre
  let selectedRows :=
    ((malTsevPrefixPinFoldProgram d default
      operation).run
        ((markers, rows),
          pre.mapIdx fun index value =>
            (index, value))).2
  have hrowLength : ∀ selected ∈ selectedRows,
      selected.length = n := by
    simpa only [selectedRows, hpins] using
      malTsevPrefixPinFoldProgram_row_length
        default operation target markers hlen
        rows hrows pre.length hk
  have hpinned : MalTsevFrame
      (MalTsevPinnedPrefix relation target
        pre.length)
      (fun tuple => List.ofFn tuple ∈
        selectedRows) := by
    simpa only [selectedRows, hpins] using
      malTsevPrefixPinFoldProgram_isFrame
        default operation hmalTsev relation
        hpreserves target markers hlen rows
        hrows hframe pre.length hk
  have hhead : selectedRows.head? =
      some row := by
    simpa only [prefixExtensionProgram_run,
      selectedRows] using houtput
  have hmember : row ∈ selectedRows :=
    List.mem_of_mem_head? (by
      simpa [Option.mem_def] using hhead)
  have hrowLen := hrowLength row hmember
  let tuple := malTsevRowTuple default n row
  have hprinted : List.ofFn tuple = row :=
    malTsevRowTuple_ofFn default row hrowLen
  have htuple : MalTsevPinnedPrefix relation
      target pre.length tuple :=
    hpinned.subset tuple (by
      rw [hprinted]
      exact hmember)
  have hprefix : (List.ofFn tuple).take
      pre.length = pre := by
    exact (ofFn_take_eq_of_prefix tuple target
      pre.length htuple.2).trans hpre
  exact ⟨hrowLen, htuple.1,
    by simpa only [hprinted] using hprefix⟩

/-- A supported full extension of the requested prefix ensures the
optional selector returns a physical row. This covers the empty
prefix and zero-variable instance as well. -/
theorem prefixExtensionProgram_complete
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin n → Fin d)
    (hsupported : relation target)
    (hpre : (List.ofFn target).take
      pre.length = pre) :
    ∃ row : List (Fin d),
      (prefixExtensionProgram d default
        operation).run
          ((markers, rows), pre) = some row := by
  have hk : pre.length ≤ n := by
    have hlen' := congrArg List.length hpre
    simp at hlen'
    omega
  have hpins := prefixPins_eq_canonical
    target pre hpre
  let selectedRows :=
    ((malTsevPrefixPinFoldProgram d default
      operation).run
        ((markers, rows),
          pre.mapIdx fun index value =>
            (index, value))).2
  have hpinned : MalTsevFrame
      (MalTsevPinnedPrefix relation target
        pre.length)
      (fun tuple => List.ofFn tuple ∈
        selectedRows) := by
    simpa only [selectedRows, hpins] using
      malTsevPrefixPinFoldProgram_isFrame
        default operation hmalTsev relation
        hpreserves target markers hlen rows
        hrows hframe pre.length hk
  obtain ⟨witness, hwitness⟩ :=
    hpinned.nonempty_of_nonempty target
      ⟨hsupported, fun _ _ => rfl⟩
  have hne : selectedRows ≠ [] :=
    List.ne_nil_of_mem hwitness
  cases hhead : selectedRows.head? with
  | none =>
      exact False.elim
        (hne (List.head?_eq_none_iff.mp hhead))
  | some row =>
      exact ⟨row, by
        simpa only [prefixExtensionProgram_run,
          selectedRows] using hhead⟩

end SymPlGH.Problem.CaiChen
