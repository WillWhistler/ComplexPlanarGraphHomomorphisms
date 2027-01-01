module

public import SymPlGH.Problem.CaiChen.CaiChenPinnedChildTypes
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackBounds
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid scanner for the next values of a physical prefix

The scanner first obtains a complete extension from the supplied
Mal'tsev frame. It then prints the possible values at the next
coordinate by pinning that same frame. Both operations are costed
standard-TM2 programs. No complete row is passed in as an oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Core

abbrev F_caiChenPhysicalPinnedScanner (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalPinnedScanner (d : ℕ) := listBitEncoding (F_caiChenPhysicalPinnedScanner d)
abbrev Rows_caiChenPhysicalPinnedScanner (d : ℕ) := listBitEncoding (Row_caiChenPhysicalPinnedScanner d)
abbrev Markers_caiChenPhysicalPinnedScanner := listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalPinnedScanner (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalPinnedScanner (Rows_caiChenPhysicalPinnedScanner d)
abbrev Input_caiChenPhysicalPinnedScanner (d : ℕ) := prodBitEncoding (State_caiChenPhysicalPinnedScanner d) (Row_caiChenPhysicalPinnedScanner d)

/-- Compute a supported complete extension and scan its possible
next-coordinate values, using only the physical source frame and
prefix. On unsupported or terminal prefixes the program still has a
total physical output, with no semantic promise. -/
noncomputable def physicalPinnedNextValuesProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))
      (List (Fin d))
      (Input_caiChenPhysicalPinnedScanner d) (Row_caiChenPhysicalPinnedScanner d) := by
  let In := Input_caiChenPhysicalPinnedScanner d
  let state : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPhysicalPinnedScanner d) :=
    projectFirst (State_caiChenPhysicalPinnedScanner d) (Row_caiChenPhysicalPinnedScanner d)
  let pre : Program _ (List (Fin d)) In (Row_caiChenPhysicalPinnedScanner d) :=
    projectSecond (State_caiChenPhysicalPinnedScanner d) (Row_caiChenPhysicalPinnedScanner d)
  let extension : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenPhysicalPinnedScanner d)) :=
    prefixExtensionProgram d default operation
  let fullRow : Program _
      (List (Fin d)) In (Row_caiChenPhysicalPinnedScanner d) :=
    (optionGetD (Row_caiChenPhysicalPinnedScanner d) []).comp extension
  let index : Program _ ℕ In natBitEncoding :=
    (lengthFramedList (F_caiChenPhysicalPinnedScanner d)).comp pre
  exact (pinnedFrameNextValuesProgram
    d default operation).comp
      (state.fanout (index.fanout fullRow))

/-- The pinned next values program computes the next values of the pinned frame. -/
@[simp] theorem physicalPinnedNextValuesProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d)) :
    (physicalPinnedNextValuesProgram d
      default operation).run
        ((markers, rows), pre) =
      (pinnedFrameNextValuesProgram d
        default operation).run
          ((markers, rows),
            (pre.length,
              (prefixExtensionProgram d
                default operation).run
                  ((markers, rows), pre) |>.getD [])) := by
  simp [physicalPinnedNextValuesProgram]

/-- The physical scanner always prints a duplicate-free value row.
This structural fact needs no semantic frame hypotheses. -/
theorem physicalPinnedNextValuesProgram_nodup
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d)) :
    ((physicalPinnedNextValuesProgram d
      default operation).run
        ((markers, rows), pre)).Nodup := by
  rw [physicalPinnedNextValuesProgram_run]
  exact pinnedFrameNextValuesProgram_nodup
    d default operation markers rows
      pre.length _

/-- For a supported nonterminal prefix and a supplied Mal'tsev
frame, the source-paid scanner prints exactly the next values with
nonempty semantic child types. -/
theorem physicalPinnedNextValuesProgram_childTypes
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (hpreLength : pre.length < n)
    (target : Fin n → Fin d)
    (hsupported : relation target)
    (hpre : (List.ofFn target).take
      pre.length = pre)
    (value : Fin d) :
    value ∈ (physicalPinnedNextValuesProgram
      d default operation).run
        ((markers, rows), pre) ↔
      ∃ classId : Fin d,
        classId ∈ prefixType relation label
          (pre ++ [value]) := by
  obtain ⟨fullRow, hfullRow⟩ :=
    prefixExtensionProgram_complete default
      operation hmalTsev relation hpreserves
        markers hlen rows hrows hframe
          pre target hsupported hpre
  obtain ⟨hrowLength, hrelation,
      hrowPre⟩ :=
    prefixExtensionProgram_sound default
      operation hmalTsev relation hpreserves
        markers hlen rows hrows hframe
          pre target hpre fullRow hfullRow
  let tuple := malTsevRowTuple default n fullRow
  have hprinted : List.ofFn tuple = fullRow :=
    malTsevRowTuple_ofFn default fullRow
      hrowLength
  have hprefix :
      (List.ofFn tuple).take pre.length =
        pre := by
    rw [hprinted]
    exact hrowPre
  let index : Fin n := ⟨pre.length, hpreLength⟩
  have hscanner :=
    pinnedFrameNextValuesProgram_childTypes
      default operation hmalTsev relation
      hpreserves label tuple markers hlen
      rows hrows hframe index value
  simpa only [physicalPinnedNextValuesProgram_run,
    hfullRow, Option.getD_some,
    ← hprinted, index, hprefix] using hscanner

/-- A nonempty prefix type supplies its own supported complete
extension, so the source-paid scanner theorem needs no separately
tracked tuple witness. -/
theorem physicalPinnedNextValuesProgram_childTypes_of_nonempty
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (hpreLength : pre.length < n)
    (hnonempty :
      (prefixType relation label pre).Nonempty)
    (value : Fin d) :
    value ∈ (physicalPinnedNextValuesProgram
      d default operation).run
        ((markers, rows), pre) ↔
      (prefixType relation label
        (pre ++ [value])).Nonempty := by
  obtain ⟨classId, hclass⟩ := hnonempty
  obtain ⟨target, hsupported, hpre, _⟩ :=
    (mem_prefixType_iff relation label
      pre classId).1 hclass
  exact physicalPinnedNextValuesProgram_childTypes
    default operation hmalTsev relation
    hpreserves label markers hlen rows
    hrows hframe pre hpreLength target
    hsupported hpre value

end SymPlGH.Problem.CaiChen
