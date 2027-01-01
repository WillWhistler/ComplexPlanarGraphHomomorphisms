module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneGradeCut
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The adjoint passage of the strand of a vacuum lift through the grade word at a position pair (Lemma 15.16)

Lemmas 15.16 and 15.17.

* `grade_strand_adj`, `grade_strand_adj_code`: the adjoint of the realized passage of the vacuum lift `x` through the
  squares of the probes of `d` is the realization of the adjoint passage of the strand of `x` through the grade word
  carried to `d` (written as the copy of the word of the grade code).
-/

@[expose] public section


set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.passcY

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.UC

without_info_trees
open scoped Notation.WC

without_info_trees
open scoped Notation.FmY

without_info_trees
open scoped Notation.c0Y

without_info_trees
open scoped Notation.ExtF

without_info_trees
open scoped Notation.hLY

without_info_trees
open scoped Notation.hWY

without_info_trees
open scoped Notation.TC

without_info_trees
open scoped Notation.uLY

without_info_trees
open scoped Notation.WTF

without_info_trees
open scoped Notation.ActF

without_info_trees
open scoped Notation.SidesF

without_info_trees
open scoped Notation.FRealF

without_info_trees
open scoped Notation.LiftF

without_info_trees
open scoped Notation.VacF

without_info_trees
open scoped Notation.BothF

without_info_trees
open scoped Notation.FB

without_info_trees
open scoped Notation.GC

without_info_trees
open scoped Notation.ZC









without_info_trees
open scoped Notation.WL

without_info_trees
open scoped Notation.TL

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CTY


without_info_trees
open scoped Notation.FExtY

without_info_trees
open scoped Notation.FSidesY

without_info_trees
open scoped Notation.FUnitY

without_info_trees
open scoped Notation.FVacY

without_info_trees
open scoped Notation.FRngY

without_info_trees
open scoped Notation.FAlphY

without_info_trees
open scoped Notation.FObjY

without_info_trees
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
open scoped Notation.FEDagY

without_info_trees
open scoped Notation.FVF

without_info_trees
open scoped Notation.TX

without_info_trees
open scoped Notation.uX

without_info_trees
open scoped Notation.symmB_2


without_info_trees
open scoped Notation.FixB

without_info_trees
open scoped Notation.HutB

without_info_trees
open scoped Notation.LawB


without_info_trees
open scoped Notation.FEWY


without_info_trees
open scoped Notation.FBWY


without_info_trees
open scoped Notation.WSX

without_info_trees
open scoped Notation.AB

without_info_trees
open scoped Notation.SqRd

without_info_trees
open scoped Notation.PiZ

without_info_trees
open scoped Notation.GWd

without_info_trees
open scoped Notation.K0

without_info_trees
open scoped Notation.XK

without_info_trees
open scoped Notation.IX

without_info_trees
open scoped Notation.KZ_2

without_info_trees
open scoped Notation.JZ

without_info_trees
open scoped Notation.RsZ

set_option maxHeartbeats 8000000 in
/-- The adjoint of the realized passage of the vacuum lift `x` through the squares of the probes of `d` is the
realization of the adjoint passage of the strand of `x` through the grade word carried to `d`. -/
theorem grade_strand_adj (d : PositionPair S.outer Y.O) (x : Bool) :
    (FEDagY).adjoint (RsZ) = (FAlphY).realize (U := GWd ⊗ copyLiftLetter Y x) (V := copyLiftLetter Y x ⊗ GWd)
      ((FEDagY).adjoint (copyStrandPassF Y x (GWd)).hom) := by
  have e3 := congrArg (fun t => (FEDagY).adjoint ((FAlphY).rincl (copyLiftLetter Y x ⊗ GWd)) ≫ t ≫
      (FAlphY).rincl (GWd ⊗ copyLiftLetter Y x)) (copyStrandPassF_grade_hom Y d x)
  exact (congrArg (FEDagY).adjoint e3.symm).trans (Realized.realize_adjoint (FAlphY) _)

set_option maxHeartbeats 8000000 in
/-- `grade_strand_adj` with the grade word carried to `d` written as the copy of the word of the grade code. -/
theorem grade_strand_adj_code (d : PositionPair S.outer Y.O) (x : Bool)
    (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) :
    (FEDagY).adjoint (RsZ) = (FAlphY).realize (U := copyWordAt Y d (GC).U ⊗ copyLiftLetter Y x)
      (V := copyLiftLetter Y x ⊗ copyWordAt Y d (GC).U)
      ((FEDagY).adjoint (copyStrandPassF Y x (copyWordAt Y d (GC).U)).hom) :=
  Y.grade_strand_adj d x

end RNatCell

end SymPlGH.Evaluation.Odd.Record
