module

public import SymPlGH.Problem.Initial.InitialDecoratedRootContour
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoRootRoster
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoBlackSuccessor

/-!
# The first root roster transition on the original drawing

At the first degree-two move, the actual original vertex rows
give the unique owners of all three named flags. The retired
centre is read as a whole word for the retained host interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_initialDegreeTwoRootRoster := FieldedNonzeroConnectedInput R
private abbrev original (x : Input_initialDegreeTwoRootRoster R) := x.val.val.val.val.graph
private abbrev map (x : Input_initialDegreeTwoRootRoster R) := publicBlockFaceMap (original R x)
abbrev W_initialDegreeTwoRootRoster := listBitEncoding physicalRootPortBits
abbrev Rows_initialDegreeTwoRootRoster := listBitEncoding W_initialDegreeTwoRootRoster

private def siteWord (x : Input_initialDegreeTwoRootRoster R) (a : Fin (map R x).dartCount) : List DecoratedRootSlot :=
  initialDecoratedRootContour R x (publicBlockFaceHost (original R x) a)

/-- Run the public graph's own step writer at clock zero. -/
def fieldedInitialCheckerboardStepProgram :
    Program (Input_initialDegreeTwoRootRoster R) FieldedCheckerboardStep (fieldedNonzeroConnectedInputBits R) fieldedCheckerboardStepBits := by
  let bits := fieldedNonzeroConnectedInputBits R
  let edgeful : Program (Input_initialDegreeTwoRootRoster R) (FieldedEvenEdgefulInput R) bits (fieldedEvenEdgefulInputBits R) :=
    (Program.eraseSubtype (fieldedEvenEdgefulInputBits R) _).comp (Program.eraseSubtype (fieldedEvenConnectedInputBits R) _)
  exact (fieldedEvenCheckerboardStepProgram R).comp (edgeful.fanout (constant bits (listBitEncoding unitBitEncoding) []))

attribute [local irreducible] fieldedEvenCheckerboardStepProgram publicBoundaryDiscMap

/-- The initial step program computes the first checkerboard step. -/
@[simp] theorem fieldedInitialCheckerboardStepProgram_run (x : Input_initialDegreeTwoRootRoster R) :
    (fieldedInitialCheckerboardStepProgram R).run x = (fieldedEvenCheckerboardStepProgram R).run (x.val.val,[]) := by
  simp only [fieldedInitialCheckerboardStepProgram,Program.comp_run,Program.fanout_run,
    Program.eraseSubtype_run,constant_run]

/-- Start the root update from the first step and the original
two-colour root roster. -/
def fieldedInitialDegreeTwoRootRosterProgram :
    Program (Input_initialDegreeTwoRootRoster R) (List DecoratedRootSlot × List (List DecoratedRootSlot))
      (fieldedNonzeroConnectedInputBits R) (prodBitEncoding W_initialDegreeTwoRootRoster Rows_initialDegreeTwoRootRoster) :=
  degreeTwoStepRootRosterProgram.comp
    ((fieldedInitialCheckerboardStepProgram R).fanout (fieldedInitialDecoratedRootContourProgram R))

attribute [local irreducible] degreeTwoStepRootCutsProgram degreeTwoStepAnchorProgram
  fieldedInitialDegreeTwoRootRosterProgram

end SymPlGH.Record
