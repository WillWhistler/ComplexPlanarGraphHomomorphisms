module

public import SymPlGH.Problem.Degree.DegreeTwoWrappedArcs
public import SymPlGH.Problem.OpenFoldedHostFaceGeometry
public import SymPlGH.Problem.Projected.ProjectedArchiveCornerProgram
public import SymPlGH.Problem.Projected.ProjectedLiveHostSelect
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Problem.Live.LiveHostReferenceCensus
/-!
# Open the original two hub corners of a folded white petal

The entry opens before the surviving exit. The saved interval
contains the tip in the inverse face order. The complement is
read from the same opened product and retains its old flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Record.ProjectedHostCornerContext Equiv.Perm

abbrev N_openFoldedWrappedArcs := natBitEncoding
abbrev OpenFoldedWrappedArcs.Names := listBitEncoding N_openFoldedWrappedArcs
open OpenFoldedWrappedArcs
abbrev Rows_openFoldedWrappedArcs := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev OpenFoldedWrappedArcs.Banks := prodBitEncoding Rows_openFoldedWrappedArcs Rows_openFoldedWrappedArcs
abbrev Step_openFoldedWrappedArcs := fieldedCheckerboardStepBits
abbrev Args_openFoldedWrappedArcs := prodBitEncoding Step_openFoldedWrappedArcs Banks
abbrev B_openFoldedWrappedArcs := boolBitEncoding

/-- Read the live row at the original exit and open the entry
and exit before separating the ordered arcs. -/
def foldedWhiteWrappedArcsProgram :
    Program DegreeTwoWrappedArcsInput (Option DegreeTwoWrappedArcsOutput)
      degreeTwoWrappedArcsInputBits (optionBitEncoding degreeTwoWrappedArcsOutputBits) := by
  let args := projectFirst Args_openFoldedWrappedArcs Names
  let step := (projectFirst Step_openFoldedWrappedArcs Banks).comp args
  let flags := foldedWhiteStepSlotsProgram.comp step
  let entry := (projectFirst N_openFoldedWrappedArcs (prodBitEncoding N_openFoldedWrappedArcs (prodBitEncoding N_openFoldedWrappedArcs B_openFoldedWrappedArcs))).comp flags
  let exit := (projectFirst N_openFoldedWrappedArcs B_openFoldedWrappedArcs).comp
    ((projectSecond N_openFoldedWrappedArcs (prodBitEncoding N_openFoldedWrappedArcs B_openFoldedWrappedArcs)).comp ((projectSecond N_openFoldedWrappedArcs (prodBitEncoding N_openFoldedWrappedArcs (prodBitEncoding N_openFoldedWrappedArcs B_openFoldedWrappedArcs))).comp
        flags))
  let marks := (originalProjectedHostMarkProgram.comp entry).fanout (originalProjectedHostMarkProgram.comp exit)
  exact projectedLiveWrappedArcsProgram.comp
    ((marks.fanout ((projectSecond Step_openFoldedWrappedArcs Banks).comp args)).fanout (projectSecond Args_openFoldedWrappedArcs Names))

attribute [local irreducible] foldedWhiteStepSlotsProgram projectedLiveWrappedArcsProgram

private def BlackBigonProjectedFactorCut.swap {tree : ProjectedHostTree} {a b : LiveHostProjectorMark}
    (cut : BlackBigonProjectedFactorCut tree (a,b)) : BlackBigonProjectedFactorCut tree (b,a) where
  forward := !cut.forward
  before := cut.before
  between := cut.between
  after := cut.after
  firstHints := cut.firstHints
  lastHints := cut.lastHints
  factors := by
    cases direction : cut.forward <;> simpa only [direction,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false] using cut.factors

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram foldedWhiteWrappedArcsProgram

end SymPlGH.Record
