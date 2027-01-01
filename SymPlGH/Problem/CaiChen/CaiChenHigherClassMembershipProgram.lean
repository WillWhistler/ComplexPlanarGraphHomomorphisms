module

public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableSemantic
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option

/-!
# Membership in one completed higher marginal class frame

The physical input contains the coordinate markers, class frame,
and query prefix. The costed witness-table printer and physical
Mal'tsev scan decide membership without evaluating a marginal
coordinate or consulting the successor split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Print one frame's physical witness table and scan a queried
prefix against it. -/
noncomputable def higherClassMembershipProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unitBitEncoding)
          (listBitEncoding
            (listBitEncoding (finBitEncoding d))))
        (listBitEncoding (finBitEncoding d)))
      boolBitEncoding := by
  let D := finBitEncoding d
  let Row := listBitEncoding D
  let Rows := listBitEncoding Row
  let Markers := listBitEncoding unitBitEncoding
  let State := prodBitEncoding Markers Rows
  let In := prodBitEncoding State Row
  let Keys := listBitEncoding
    (prodBitEncoding natBitEncoding D)
  let Table := prodBitEncoding Keys Rows
  let Printed := prodBitEncoding Table
    (optionBitEncoding Row)
  let ScanContext := prodBitEncoding natBitEncoding
    (prodBitEncoding Row Table)
  let ScanPayload := prodBitEncoding boolBitEncoding Row
  let state : Program _ _ In State := projectFirst State Row
  let target : Program _ _ In Row := projectSecond State Row
  let markers : Program _ _ In Markers :=
    (projectFirst Markers Rows).comp state
  let arity : Program _ _ In natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp markers
  let printed : Program _ _ In Printed :=
    (malTsevFrameNormalizedShortTableProgram d operation).comp
      state
  let table : Program _ _ In Table :=
    (projectFirst Table (optionBitEncoding Row)).comp
      printed
  let base : Program _ _ In (optionBitEncoding Row) :=
    (projectSecond Table (optionBitEncoding Row)).comp
      printed
  let flag : Program _ _ In boolBitEncoding :=
    (optionIsSome Row).comp base
  let current : Program _ _ In Row :=
    (optionGetD Row []).comp base
  let context : Program _ _ In ScanContext :=
    arity.fanout (target.fanout table)
  let payload : Program _ _ In ScanPayload :=
    flag.fanout current
  exact (malTsevWitnessPhysicalScanProgram d default
    operation).comp (context.fanout payload)

/-- The higher class membership program tests membership of the printed row. -/
@[simp] theorem higherClassMembershipProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d)))
    (target : List (Fin d)) :
    let printed :=
      (malTsevFrameNormalizedShortTableProgram d
        operation).run (markers, frames)
    (higherClassMembershipProgram d default operation).run
      ((markers, frames), target) =
      (malTsevWitnessPhysicalScanProgram d default
        operation).run
          ((markers.length, (target, printed.1)),
            (printed.2.isSome, printed.2.getD [])) := by
  rfl

/-- On canonical physical rows, the class scan is exact under the
supplied frame, Mal'tsev, and preservation hypotheses. -/
theorem higherClassMembershipProgram_eq_true_iff
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (hpreserves : PreservesRelation operation relation)
    (target : Fin n → Fin d) :
    (higherClassMembershipProgram d default operation).run
      ((List.replicate n (), frames.map List.ofFn),
        List.ofFn target) = true ↔ relation target := by
  rw [higherClassMembershipProgram_run]
  simpa using
    (malTsevFrameNormalizedPrinter_scan_eq_true_iff
      relation frames hframe operation hmalTsev hpreserves
      default target)

private theorem unit_markers_eq_replicate
    (markers : List Unit) :
    markers = List.replicate markers.length () := by
  apply List.ext_getElem
  · simp
  · intro position hleft hright
    cases markers[position]
    rfl

/-- The scan applies directly to the printed physical class frame.
Its row-length, frame, operation, and preservation resources are
exactly those provided for a completed class entry. -/
theorem higherClassMembershipProgram_physical_eq_true_iff
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (hpreserves : PreservesRelation operation relation)
    (target : Fin n → Fin d) :
    (higherClassMembershipProgram d default operation).run
      ((markers, rows), List.ofFn target) = true ↔
        relation target := by
  let typedRows := malTsevTypedRows default n rows
  have htypedFrame : MalTsevFrame relation
      (fun tuple => tuple ∈ typedRows) :=
    malTsevFrame_typedRows default relation
      rows hrows hframe
  have hmarkers : markers = List.replicate n () := by
    simpa only [hlen] using
      unit_markers_eq_replicate markers
  have hphysical : typedRows.map List.ofFn = rows :=
    malTsevTypedRows_map_ofFn default rows hrows
  rw [hmarkers, ← hphysical]
  exact higherClassMembershipProgram_eq_true_iff
    default operation hmalTsev relation typedRows
      htypedFrame hpreserves target

end SymPlGH.Problem.CaiChen
