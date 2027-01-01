module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardCorrect
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceDotSign
public import SymPlGH.Complexity.Structured.FramedListSelect
public import PlanarHom.PairProjectionMachines

/-!
# Compute a selected checkerboard on the original dart table

The face equations are unchanged. Each edge equation reads the
component tag at its original dart address. The same parity solver
therefore specializes to the usual checkerboard when every tag is true.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open PlanarHom.PlanarityParitySolver

abbrev N_selectedCheckerboardProgram := natBitEncoding
abbrev B_selectedCheckerboardProgram := boolBitEncoding
abbrev SelectedCheckerboardProgram.LB := listBitEncoding B_selectedCheckerboardProgram
open SelectedCheckerboardProgram
abbrev ConstraintBits := constraintCode.toFinEncoding
abbrev SelectedCheckerboardProgram.Constraints := listBitEncoding ConstraintBits
/-- The bit encoding of pairs of `checkerboardMapBits` and `LB`. -/
abbrev selectedCheckerboardInputBits := prodBitEncoding checkerboardMapBits LB

open PlanarHom.Complexity PairProjectionMachines in
def selectedConstraintProgram :
    Program (List Bool × Constraint) Constraint (prodBitEncoding LB ConstraintBits) ConstraintBits := by
  let tailCode := BitEncoding.nat.prod BitEncoding.bool
  let flags := projectFirst LB ConstraintBits
  let entry := projectSecond LB ConstraintBits
  let source := ((fp_fst BitEncoding.nat tailCode).toLocalProgram N_selectedCheckerboardProgram (fun _ => rfl)).comp entry
  let target := (((fp_snd BitEncoding.nat tailCode).comp
    (fp_fst BitEncoding.nat BitEncoding.bool)).toLocalProgram N_selectedCheckerboardProgram (fun _ => rfl)).comp entry
  let difference := (((fp_snd BitEncoding.nat tailCode).comp
    (fp_snd BitEncoding.nat BitEncoding.bool)).toLocalProgram B_selectedCheckerboardProgram (fun _ => rfl)).comp entry
  let selected := (selectFramedListGetD B_selectedCheckerboardProgram false).comp (source.fanout flags)
  let charge := andBoolProgram.comp (difference.fanout selected)
  exact (((FP.ofLocalProgram source).transportOutput (fun _ => rfl)).pair
    (((FP.ofLocalProgram target).transportOutput (fun _ => rfl)).pair
      ((FP.ofLocalProgram charge).transportOutput (fun _ => rfl)))).toLocalProgram _ (fun _ => rfl)

@[simp] theorem selectedConstraintProgram_run (flags : List Bool) (i j : ℕ) (difference : Bool) :
    selectedConstraintProgram.run (flags,(i,j,difference)) =
      (i,j,difference && flags[i]?.getD false) := rfl

/-- Read the selected component tags into the original edge constraints. -/
def selectedCheckerboardConstraintsProgram :
    Program ((List ℕ × List ℕ) × List Bool) (List Constraint) selectedCheckerboardInputBits Constraints := by
  let flags := projectSecond checkerboardMapBits LB
  let constraints := checkerboardConstraintsProgram.comp (projectFirst checkerboardMapBits LB)
  exact (retainedWordRow selectedConstraintProgram).comp (flags.fanout constraints)

open PlanarHom.Complexity in
/-- The costed checkerboard solver on the unchanged numbered map. -/
def numberedSelectedCheckerboardProgram :
    Program ((List ℕ × List ℕ) × List Bool) (Bool × PlanarHom.PlanarityParitySolver.Assignment)
      selectedCheckerboardInputBits checkerboardSolutionBits :=
  ((PlanarHom.SourceListRecode.fp_recode constraintCode).comp fp_computed).toLocalProgram _ (fun _ => rfl) |>.comp
    selectedCheckerboardConstraintsProgram

/-- Running `numberedSelectedCheckerboardProgram` on `(tables,flags)` returns `computed
    (selectedCheckerboardConstraintsProgram.run (tables,flags))`. -/
@[simp] theorem numberedSelectedCheckerboardProgram_run (tables : List ℕ × List ℕ) (flags : List Bool) :
    numberedSelectedCheckerboardProgram.run (tables,flags) =
      computed (selectedCheckerboardConstraintsProgram.run (tables,flags)) := rfl

end SymPlGH.Record
