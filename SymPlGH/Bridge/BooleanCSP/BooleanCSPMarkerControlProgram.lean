module

public import SymPlGH.Bridge.MarkerLeafNumericFold
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerSchedule
public import SymPlGH.Bridge.Gaussian.GaussianPlacedChartBlocksProgram
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.TM2.NatShift

/-!
# Physical marker controls from ordered incidence rows

One marker is attached after the last listed occurrence of each
nonempty variable row. An empty row gives an isolated marker. This
machine reads the complete left-side row frames of a public raw code
and prints one Boolean/site control pair per row in source-paid order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Bridge.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2NatShift
open SymPlGH.Problem.CSP
open scoped Classical

abbrev BooleanCSPMarkerControlProgram.N := natBitEncoding
open BooleanCSPMarkerControlProgram
abbrev BooleanCSPMarkerControlProgram.NL := listBitEncoding N
abbrev BooleanCSPMarkerControlProgram.B := boolBitEncoding
abbrev BooleanCSPMarkerControlProgram.Control := prodBitEncoding B N
abbrev FlatRows := listBitEncoding flatRowEncoding

/-- The total numeric control for one ordered variable row. -/
def markerControlFromPorts (ports : List ℕ) : Bool × ℕ :=
  (decide (0 < ports.length),
    2 * (ports.reverse[0]?.getD 0))

/-- A nonempty numeric row attaches at its final listed occurrence. -/
theorem markerControlFromPorts_ofFn_succ
    {n : ℕ} (port : Fin (n + 1) → ℕ) :
    markerControlFromPorts (List.ofFn port) =
      (true, 2 * port (Fin.last n)) := by
  have hnonempty : List.ofFn port ≠ [] := by simp
  have hlast : (List.ofFn port).reverse[0]? =
      some (port (Fin.last n)) := by
    rw [← List.head?_eq_getElem?, List.head?_reverse,
      List.getLast?_eq_getLast_of_ne_nil hnonempty,
      List.getLast_ofFn_succ]
  simp only [markerControlFromPorts, List.length_ofFn,
    Nat.zero_lt_succ, decide_true, hlast, Option.getD_some]

/-- The marker control of an empty port list is `(false, 0)`. -/
theorem markerControlFromPorts_nil :
    markerControlFromPorts [] = (false, 0) := rfl

/-- The total control on a finite indexed row chooses its final port
exactly when the row is nonempty. -/
theorem markerControlFromPorts_ofFn
    {n : ℕ} (port : Fin n → ℕ) :
    markerControlFromPorts (List.ofFn port) =
      if h : 0 < n then
        (true, 2 * port ⟨n - 1, by omega⟩)
      else (false, 0) := by
  cases n with
  | zero =>
      simp [markerControlFromPorts_nil]
  | succ n =>
      simpa [Fin.last] using markerControlFromPorts_ofFn_succ port

noncomputable def flatRowPortsProgram :
    Program FlatRow (List ℕ) flatRowEncoding NL :=
  projectSecond N NL

noncomputable def flatRowLastPortProgram :
    Program FlatRow ℕ flatRowEncoding N := by
  let reversed := (reverseFramedList N).comp flatRowPortsProgram
  let zero := constant flatRowEncoding N 0
  exact (selectFramedListGetD N 0).comp
    (zero.fanout reversed)

noncomputable def flatRowNonemptyProgram :
    Program FlatRow Bool flatRowEncoding B := by
  let count := (lengthFramedList N).comp flatRowPortsProgram
  let zero := constant flatRowEncoding N 0
  exact lessThan.comp (zero.fanout count)

/-- Costed last-occurrence control for one physical flat row. -/
noncomputable def flatRowMarkerControlProgram :
    Program FlatRow (Bool × ℕ) flatRowEncoding Control :=
  flatRowNonemptyProgram.fanout
    (doubleProgram.comp flatRowLastPortProgram)

/-- The row marker control program computes the marker control of the ports of a row. -/
@[simp] theorem flatRowMarkerControlProgram_run
    (row : FlatRow) :
    flatRowMarkerControlProgram.run row =
      markerControlFromPorts row.2 := by
  rcases row with ⟨label, ports⟩
  rfl

/-- Print the control row for all physical left vertices. -/
noncomputable def flatRowsMarkerControlProgram :
    Program (List FlatRow) (List (Bool × ℕ))
      FlatRows (listBitEncoding Control) :=
  mapFramedList flatRowMarkerControlProgram

/-- The rows marker control program computes the marker control of each row. -/
@[simp] theorem flatRowsMarkerControlProgram_run
    (rows : List FlatRow) :
    flatRowsMarkerControlProgram.run rows =
      rows.map (fun row => markerControlFromPorts row.2) := by
  simp [flatRowsMarkerControlProgram]

/-- Extract the left flat rows from a raw code and print the controls
without supplying a separate trace word. -/
noncomputable def rawCodeMarkerControlProgram :
    Program RawCode (List (Bool × ℕ))
      rawCodeBitEncoding (listBitEncoding Control) :=
  flatRowsMarkerControlProgram.comp
    ((projectFirst FlatRows FlatRows).comp rawCodeFlatSidesProgram)

/-- The marker control program computes the marker controls of the left rows. -/
@[simp] theorem rawCodeMarkerControlProgram_run (code : RawCode) :
    rawCodeMarkerControlProgram.run code =
      code.left.map (fun row =>
        markerControlFromPorts (row.ports.map Fin.val)) := by
  change flatRowsMarkerControlProgram.run
    (code.left.map flattenRow) = _
  rw [flatRowsMarkerControlProgram_run]
  simp [flattenRow, List.map_map, Function.comp_def]

/-- At a numbered CSP variable row, the physical last-port control
is the anchor selected by the geometric marker schedule. -/
theorem BooleanCSPIncidenceCodeOrder.markerControl_localRow
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (row : Fin (Fintype.card problem.Variable)) :
    markerControlFromPorts
        (List.ofFn fun port : Fin
          (numbering.variableArity problem row) =>
          (numbering.occurrenceIndex
            ((numbering.localIndex
              (numbering.variableIndex.symm row)).symm port).1).val) =
      if h : 0 < numbering.variableArity problem row then
        (true, numbering.markerAnchorNat problem
          (numbering.variableIndex.symm row) h)
      else (false, 0) := by
  rw [markerControlFromPorts_ofFn]
  split_ifs with hpositive
  · rfl
  · rfl

/-- The source-paid raw-code scanner returns precisely the local
attach/isolated choices in variable-number order. -/
theorem BooleanCSPIncidenceCodeOrder.markerControlProgram_run
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    rawCodeMarkerControlProgram.run (numbering.rawCode problem) =
      List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
        if h : 0 < numbering.variableArity problem row then
          (true, numbering.markerAnchorNat problem
            (numbering.variableIndex.symm row) h)
        else (false, 0) := by
  rw [rawCodeMarkerControlProgram_run]
  simp only [BooleanCSPIncidenceCodeOrder.rawCode,
    List.map_ofFn]
  congr 1
  funext row
  change markerControlFromPorts
    ((List.ofFn fun port : Fin
      (numbering.variableArity problem row) =>
      numbering.occurrenceIndex
        ((numbering.localIndex
          (numbering.variableIndex.symm row)).symm port).1).map Fin.val) = _
  rw [List.map_ofFn]
  exact numbering.markerControl_localRow problem row

/-- The physical control row is exactly the marker schedule's row,
including isolated variables and the evolving-map bounds checks. -/
theorem BooleanCSPIncidenceCodeOrder.markerControlProgram_eq_schedule
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    rawCodeMarkerControlProgram.run (numbering.rawCode problem) =
      markerLeafScheduleControls (numbering.markerSchedule problem)
        (toMapCode (numbering.rawCode problem)
          (canonicalRotation (numbering.rawCode problem)
            (numbering.leftIncidence problem)
            (numbering.rightIncidence problem)))
        (Fintype.card problem.Variable) := by
  rw [numbering.markerControlProgram_run,
    markerLeafScheduleControls_eq_ofFn]
  congr 1
  funext row
  by_cases hpositive : 0 < numbering.variableArity problem row
  · have hstep := numbering.markerSchedule_positive
      problem row hpositive
    change numbering.markerSchedule problem row.val
      ((numbering.markerSchedule problem).build row.val
        (toMapCode (numbering.rawCode problem)
          (canonicalRotation (numbering.rawCode problem)
            (numbering.leftIncidence problem)
            (numbering.rightIncidence problem)))) =
        some ⟨numbering.markerAnchorNat problem
          (numbering.variableIndex.symm row) hpositive, by
            have hbase := numbering.markerAnchorNat_lt_base
              problem (numbering.variableIndex.symm row) hpositive
            have hcount :=
              (numbering.markerSchedule problem).build_dartCount
                row.val (toMapCode (numbering.rawCode problem)
                  (canonicalRotation (numbering.rawCode problem)
                    (numbering.leftIncidence problem)
                    (numbering.rightIncidence problem)))
            change ((numbering.markerSchedule problem).build row.val
              (toMapCode (numbering.rawCode problem)
                (canonicalRotation (numbering.rawCode problem)
                  (numbering.leftIncidence problem)
                  (numbering.rightIncidence problem)))).dartCount =
                (numbering.rawCode problem).edgeCount * 2 +
                  2 * row.val at hcount
            omega⟩ at hstep
    simp only [dite_eq_left hpositive, hstep]
  · have hzero : numbering.variableArity problem row = 0 := by omega
    have hstep := numbering.markerSchedule_isolated
      problem row hzero
      ((numbering.markerSchedule problem).build row.val
        (toMapCode (numbering.rawCode problem)
          (canonicalRotation (numbering.rawCode problem)
            (numbering.leftIncidence problem)
            (numbering.rightIncidence problem))))
    simp only [dite_eq_right hpositive, hstep]

end SymPlGH.Bridge
