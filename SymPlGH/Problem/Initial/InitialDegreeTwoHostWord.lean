module

public import SymPlGH.Problem.Initial.InitialDegreeTwoRootRoster
public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedCollarProgram
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostCharts
public import SymPlGH.Source.Map.MapOrbitPortList
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostSuccessor
public import SymPlGH.Problem.Initial.InitialHostOwner

/-!
# Read the original degree-two host at the selected control

The paid face tour recovers the original socket addresses in positive
order. It exposes the centre's unique corner between the two controls.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_initialDegreeTwoHostWord := FieldedNonzeroConnectedInput R
private abbrev original (x : Input_initialDegreeTwoHostWord R) := x.val.val.val.val.graph
private abbrev map (x : Input_initialDegreeTwoHostWord R) := publicBlockFaceMap (original R x)
abbrev I_initialDegreeTwoHostWord := fieldedNonzeroConnectedInputBits R
abbrev N_initialDegreeTwoHostWord := natBitEncoding
abbrev Row_initialDegreeTwoHostWord := listBitEncoding checkerboardSocketPairBits
private abbrev step (x : Input_initialDegreeTwoHostWord R) := (fieldedInitialCheckerboardStepProgram R).run x

/-- Read the original host word starting at the incoming black
control selected by the actual first step. -/
def fieldedInitialDegreeTwoHostWordProgram : Program (Input_initialDegreeTwoHostWord R) (List CheckerboardSocketPair) (I_initialDegreeTwoHostWord R) Row_initialDegreeTwoHostWord := by
  let seed := fieldedNonzeroConnectedSeedProgram R
  let numbered := (seededCheckerboardMapProgram.restrictInput (predicate := HasEvenCheckerboardLaw R)).comp seed
  let tables := (projectFirst checkerboardMapBits N_initialDegreeTwoHostWord).comp numbered
  let anchor := degreeTwoStepAnchorProgram.comp (fieldedInitialCheckerboardStepProgram R)
  let cycle := selectedFaceDartTourProgram.comp (tables.fanout anchor)
  let negative := numberedCheckerboardNegativeRosterProgram.comp tables
  let count := (lengthFramedList N_initialDegreeTwoHostWord).comp negative
  exact (retainedWordRow checkerboardBlackSocketPairProgram).comp (count.fanout cycle)

attribute [local irreducible] publicBoundaryDiscMap fieldedInitialCheckerboardStepProgram
  degreeTwoStepAnchorProgram

/-- The retained host starts at the surviving control and keeps
every old socket in the tail of the opened face word. -/
def fieldedInitialDegreeTwoRetainedHostProgram :
    Program (Input_initialDegreeTwoHostWord R) (List CheckerboardSocketPair) (I_initialDegreeTwoHostWord R) Row_initialDegreeTwoHostWord :=
  let tail := dropFirstFramedList checkerboardSocketPairBits
  tail.comp (tail.comp (fieldedInitialDegreeTwoHostWordProgram R))

end SymPlGH.Record
