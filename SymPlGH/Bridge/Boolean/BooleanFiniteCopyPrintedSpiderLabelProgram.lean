module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderLabels
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderFold
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid chosen palette labels of a printed copy spider

The fixed degree-zero and degree-one seeds have fixed label rows.
Each further physical fork appends the fixed fork's label row. The
printer repeats that row once per unary occurrence marker and emits
the exact labels carried by the actual planar certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

abbrev BooleanFiniteCopyPrintedSpiderLabelProgram.Label := Bool × ℕ
open BooleanFiniteCopyPrintedSpiderLabelProgram
abbrev BooleanFiniteCopyPrintedSpiderLabelProgram.LabelEncoding :=
  prodBitEncoding boolBitEncoding natBitEncoding
abbrev BooleanFiniteCopyPrintedSpiderLabelProgram.LabelRows := listBitEncoding LabelEncoding

/-- Fixed chosen labels of the one-port seed. -/
noncomputable def printedCopyZeroLabels : List Label :=
  List.ofFn (printedCopySpider palette resource 0).cert.labels

/-- Fixed chosen labels of the two-port seed. -/
noncomputable def printedCopyOneLabels : List Label :=
  List.ofFn (printedCopySpider palette resource 1).cert.labels

/-- Fixed chosen labels appended by each further fork. -/
noncomputable def printedCopyForkLabels : List Label :=
  List.ofFn (resource.forkBoundary palette).cert.labels

set_option maxHeartbeats 1000000 in
/-- The actual palette labels of a positive-degree printed copy
spider are a fixed seed followed by one fixed block per extra port. -/
theorem printedCopySpider_labels_positive (n : ℕ) :
    List.ofFn (printedCopySpider palette resource (n + 1)).cert.labels =
      printedCopyOneLabels palette resource ++
        (List.replicate n
          (printedCopyForkLabels palette resource)).flatten := by
  induction n with
  | zero =>
      simp [printedCopyOneLabels]
  | succ n ih =>
      have hstep := printedCopySpider_labels_more palette resource n
      change List.ofFn
          (printedCopySpider palette resource (n + 2)).cert.labels =
        printedCopyOneLabels palette resource ++
          (List.replicate (n + 1)
            (printedCopyForkLabels palette resource)).flatten
      calc
        _ = List.ofFn
              (printedCopySpider palette resource (n + 1)).cert.labels ++
            printedCopyForkLabels palette resource := by
          unfold printedCopyForkLabels
          exact hstep
        _ = (printedCopyOneLabels palette resource ++
              (List.replicate n
                (printedCopyForkLabels palette resource)).flatten) ++
            printedCopyForkLabels palette resource := by rw [ih]
        _ = _ := by
          rw [List.replicate_succ']
          simp only [List.flatten_append,
            List.flatten_singleton, List.append_assoc]

/-- Each physical marker prints one fixed fork label block. -/
noncomputable def printedCopyForkLabelBlocksProgram :
    Program ℕ (List (List Label))
      unaryNatBitEncoding (listBitEncoding LabelRows) :=
  (mapFramedList
    (constant unitBitEncoding LabelRows
      (printedCopyForkLabels palette resource))).comp
        (unaryMarkers.comp predecessorUnary)

/-- The fork label blocks program lists `degree - 1` fork label blocks. -/
@[simp] theorem printedCopyForkLabelBlocksProgram_run
    (degree : ℕ) :
    (printedCopyForkLabelBlocksProgram palette resource).run degree =
      List.replicate (degree - 1)
        (printedCopyForkLabels palette resource) := by
  change (List.replicate (degree - 1) ()).map
      (constant unitBitEncoding LabelRows
        (printedCopyForkLabels palette resource)).run = _
  have hfunction :
      (constant unitBitEncoding LabelRows
        (printedCopyForkLabels palette resource)).run =
        fun _ : Unit => printedCopyForkLabels palette resource := by
    funext marker
    exact constant_run unitBitEncoding LabelRows
      (printedCopyForkLabels palette resource) marker
  rw [hfunction]
  simp

/-- Print the chosen palette-label row for every positive degree. -/
noncomputable def positivePrintedCopyLabelsProgram :
    Program ℕ (List Label) unaryNatBitEncoding LabelRows :=
  (appendFramedList LabelEncoding).comp
    ((constant unaryNatBitEncoding LabelRows
      (printedCopyOneLabels palette resource)).fanout
      ((flattenFramedList LabelEncoding).comp
        (printedCopyForkLabelBlocksProgram palette resource)))

/-- The copy labels program lists the labels of the printed copy spider. -/
@[simp] theorem positivePrintedCopyLabelsProgram_run
    (degree : ℕ) :
    (positivePrintedCopyLabelsProgram palette resource).run degree =
      printedCopyOneLabels palette resource ++
        (List.replicate (degree - 1)
          (printedCopyForkLabels palette resource)).flatten := by
  simp [positivePrintedCopyLabelsProgram]

/-- A standard-TM2 printer for the actual certificate's chosen
palette-label row at every unary degree. -/
noncomputable def unaryPrintedCopyLabelsProgram :
    Program ℕ (List Label) unaryNatBitEncoding LabelRows :=
  (selectByBool LabelRows).comp
    (unaryPrintedSpiderZeroTest.fanout
      ((constant unaryNatBitEncoding LabelRows
        (printedCopyZeroLabels palette resource)).fanout
        (positivePrintedCopyLabelsProgram palette resource)))

/-- The label printer agrees with the actual printed-spider
certificate at every degree, including the isolated-variable case. -/
theorem unaryPrintedCopyLabelsProgram_run
    (degree : ℕ) :
    (unaryPrintedCopyLabelsProgram palette resource).run degree =
      List.ofFn (printedCopySpider palette resource degree).cert.labels := by
  cases degree with
  | zero =>
      simp [unaryPrintedCopyLabelsProgram,
        unaryPrintedSpiderZeroTest, printedCopyZeroLabels]
  | succ n =>
      simp only [unaryPrintedCopyLabelsProgram,
        Program.comp_run, Program.fanout_run,
        unaryPrintedSpiderZeroTest, unaryToBinary_run,
        constant_run, equal_run,
        Nat.succ_ne_zero, decide_false,
        selectByBool_run, positivePrintedCopyLabelsProgram_run]
      simp
      exact (printedCopySpider_labels_positive palette resource n).symm

end SymPlGH.Bridge
