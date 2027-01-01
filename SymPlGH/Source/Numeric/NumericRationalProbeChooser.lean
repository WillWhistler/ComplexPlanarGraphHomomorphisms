module

public import SymPlGH.Source.Numeric.NumericRationalSegmentCrossing
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RationalFirstNonzeroProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic

/-!
# Select an exterior rational probe avoiding every listed corner

The exterior line lies strictly to the right of the target.
At most one endpoint on that line is forbidden by each corner.
Try one more integer height than the number of printed corners.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

/-- A probe request: a point, a rational radius and the list of corners to avoid. -/
abbrev RationalProbeRequest := (RationalPlanePoint × ℚ) × List RationalPlanePoint

abbrev N_numericRationalProbeChooser := natBitEncoding
abbrev Q_numericRationalProbeChooser := ratBitEncoding
abbrev B_numericRationalProbeChooser := boolBitEncoding
abbrev NumericRationalProbeChooser.P := prodBitEncoding Q_numericRationalProbeChooser Q_numericRationalProbeChooser
open NumericRationalProbeChooser
abbrev NumericRationalProbeChooser.Points := listBitEncoding P
abbrev NumericRationalProbeChooser.Base := prodBitEncoding P Q_numericRationalProbeChooser
abbrev Input_numericRationalProbeChooser := prodBitEncoding Base Points
abbrev NumericRationalProbeChooser.Choice := prodBitEncoding Base N_numericRationalProbeChooser
abbrev NumericRationalProbeChooser.Test := prodBitEncoding Choice P

/-- The direction test at one chart corner. -/
def rationalProbeCornerDet (target : RationalPlanePoint) (right : ℚ) (height : ℕ) (corner : RationalPlanePoint) : ℚ :=
  rationalPlaneCross (rationalPlaneDifference (right,height) target) (rationalPlaneDifference corner target)

/-- Choose from the finitely many heights whose lines miss every named corner. -/
def rationalProbeHeight (req : RationalProbeRequest) : ℕ :=
  ((List.range (req.2.length+1)).filter
    (fun j => req.2.all (fun c => decide (rationalProbeCornerDet req.1.1 req.1.2 j c ≠ 0)))).headD 0

noncomputable def cornerDetProgram :
    Program (((RationalPlanePoint × ℚ) × ℕ) × RationalPlanePoint) ℚ Test Q_numericRationalProbeChooser := by
  let candidate := projectFirst Choice P
  let corner := projectSecond Choice P
  let base := (projectFirst Base N_numericRationalProbeChooser).comp candidate
  let target := (projectFirst P Q_numericRationalProbeChooser).comp base
  let right := (projectSecond P Q_numericRationalProbeChooser).comp base
  let y := naturalToRational.comp ((projectSecond Base N_numericRationalProbeChooser).comp candidate)
  let outgoing := rationalPlaneDifferenceProgram.comp ((right.fanout y).fanout target)
  let offset := rationalPlaneDifferenceProgram.comp (corner.fanout target)
  exact rationalPlaneCrossProgram.comp (outgoing.fanout offset)

@[simp] theorem cornerDetProgram_run (target : RationalPlanePoint) (right : ℚ)
    (j : ℕ) (corner : RationalPlanePoint) :
    cornerDetProgram.run (((target,right),j),corner) = rationalProbeCornerDet target right j corner := by
  simp [cornerDetProgram,rationalProbeCornerDet]

noncomputable def candidateClearProgram :
    Program (RationalProbeRequest × ℕ) Bool (prodBitEncoding Input_numericRationalProbeChooser N_numericRationalProbeChooser) B_numericRationalProbeChooser := by
  let request := projectFirst Input_numericRationalProbeChooser N_numericRationalProbeChooser
  let height := projectSecond Input_numericRationalProbeChooser N_numericRationalProbeChooser
  let base := (projectFirst Base Points).comp request
  let corners := (projectSecond Base Points).comp request
  let negate := ofFiniteDomain B_numericRationalProbeChooser B_numericRationalProbeChooser Bool.not
  let bad := negate.comp (rationalNonzeroProgram.comp cornerDetProgram)
  let any := anyBoolFramedListProgram.comp ((retainedWordRow bad).comp ((base.fanout height).fanout corners))
  exact negate.comp any

@[simp] theorem candidateClearProgram_run (req : RationalProbeRequest) (j : ℕ) :
    candidateClearProgram.run (req,j) =
      req.2.all (fun c => decide (rationalProbeCornerDet req.1.1 req.1.2 j c ≠ 0)) := by
  rcases req with ⟨⟨target,right⟩,corners⟩
  simp only [candidateClearProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,ofFiniteDomain_run,retainedWordRow_run]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,anyBoolFramedListProgram_eq_true_iff,List.all_eq_true]
  push Not
  simp [rationalNonzeroProgram_run]

noncomputable def probeHeightProgram : Program RationalProbeRequest ℕ Input_numericRationalProbeChooser N_numericRationalProbeChooser := by
  let corners := projectSecond Base Points
  let range := unaryRange.comp ((framedListLengthUnary P).comp corners)
  let last := (lengthFramedList P).comp corners
  let heights := (appendSingletonFramedList N_numericRationalProbeChooser).comp (range.fanout last)
  let indexed := (retainedWordRow (Program.identity (prodBitEncoding Input_numericRationalProbeChooser N_numericRationalProbeChooser))).comp
    ((Program.identity Input_numericRationalProbeChooser).fanout heights)
  let allowed := (filterFramedList candidateClearProgram).comp indexed
  let names := (mapFramedList (projectSecond Input_numericRationalProbeChooser N_numericRationalProbeChooser)).comp allowed
  exact (selectFramedListGetD N_numericRationalProbeChooser 0).comp ((constant Input_numericRationalProbeChooser N_numericRationalProbeChooser 0).fanout names)

@[simp] theorem probeHeightProgram_run (req : RationalProbeRequest) :
    probeHeightProgram.run req = rationalProbeHeight req := by
  have first (l : List ℕ) : l[0]?.getD 0 = l.headD 0 := by
    cases l <;> rfl
  simp only [probeHeightProgram,rationalProbeHeight,Program.comp_run,Program.fanout_run,constant_run,
    projectSecond_run,Program.identity_run,unaryRange_run,framedListLengthUnary_run,lengthFramedList_run,
    appendSingletonFramedList_run,retainedWordRow_run,filterFramedList_run,mapFramedList_run,
    selectFramedListGetD_run,first,← List.range_succ,List.filter_map,List.map_map,Function.comp_def,
    candidateClearProgram_run]
  simp

/-- Produce the actual directed segment, from the exterior line
towards the named target. -/
noncomputable def rationalProbeChooserProgram : Program RationalProbeRequest RationalSweptSegment Input_numericRationalProbeChooser rationalSweptSegmentEncoding := by
  let base := projectFirst Base Points
  let target := (projectFirst P Q_numericRationalProbeChooser).comp base
  let right := (projectSecond P Q_numericRationalProbeChooser).comp base
  let height := naturalToRational.comp probeHeightProgram
  exact (right.fanout height).fanout target

/-- The probe chooser returns the request's point with the probe height, and its name. -/
@[simp] theorem rationalProbeChooserProgram_run (req : RationalProbeRequest) :
    rationalProbeChooserProgram.run req = ((req.1.2,(rationalProbeHeight req : ℚ)),req.1.1) := by
  simp [rationalProbeChooserProgram]

end SymPlGH.Source
