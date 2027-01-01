module

public import SymPlGH.Diagram.RawVerticalFoldMachineBound
public import SymPlGH.Diagram.RawGlueMachineFields

/-!
# Uniform raw machine for nested vertical gluing

The original boundary-flag row supplies a physical driver. A binary
remaining-pair counter makes each step close the adjacent middle pair until
the requested arity is exhausted. The machine is total on raw records; on
well-sized inputs it equals the specified recursive vertical fold.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev indexPairEncoding_rawVerticalFoldMachine : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

abbrev RawVerticalFoldMachine.boundaryRowEncoding : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding
open RawVerticalFoldMachine

noncomputable def RawVerticalFoldMachine.inputCodeProgram :
    Program GlueInterfaceInput RawShapeCode
      glueInterfaceInputBitEncoding bitEncoding :=
  projectFirst bitEncoding indexPairEncoding_rawVerticalFoldMachine

noncomputable def RawVerticalFoldMachine.inputCountsProgram :
    Program GlueInterfaceInput (ℕ × ℕ)
      glueInterfaceInputBitEncoding indexPairEncoding_rawVerticalFoldMachine :=
  projectSecond bitEncoding indexPairEncoding_rawVerticalFoldMachine

noncomputable def RawVerticalFoldMachine.initialStateProgram :
    Program GlueInterfaceInput GlueFoldMachineState
      glueInterfaceInputBitEncoding
      glueFoldMachineStateEncoding :=
  inputCountsProgram.fanout inputCodeProgram

noncomputable def RawVerticalFoldMachine.originalBoundaryRowProgram :
    Program GlueInterfaceInput (List ℕ)
      glueInterfaceInputBitEncoding
      boundaryRowEncoding :=
  (fixedNaturalRowProgram 7).comp inputCodeProgram

/-- A single standard two-tape program iterates all physically driven
adjacent-middle closures, with an explicit cubic prefix-state bound. -/
noncomputable def verticalFoldThreadedProgram :
    Program (GlueFoldMachineState × List ℕ)
      GlueFoldMachineState
      (inputEncoding glueFoldMachineStateEncoding
        natBitEncoding)
      glueFoldMachineStateEncoding :=
  threadedListFold
    glueFoldMachineStateEncoding natBitEncoding
    verticalFoldMachineStepProgram
    100 3 verticalFoldMachineStep_intermediateSizeBound

/-- A total raw program. It executes the requested number of pair closures
when that many physical boundary entries are present. -/
noncomputable def verticalFoldBoundedProgram :
    Program GlueInterfaceInput RawShapeCode
      glueInterfaceInputBitEncoding bitEncoding :=
  (projectSecond indexPairEncoding_rawVerticalFoldMachine bitEncoding).comp
    (verticalFoldThreadedProgram.comp
      (initialStateProgram.fanout originalBoundaryRowProgram))

/-- On a sufficiently long input boundary row, the machine computes the
exact nested middle-pair fold. -/
theorem verticalFoldBoundedProgram_run
    (code : RawShapeCode) (outer arity : ℕ)
    (henough : arity ≤ code.boundaryFlag.length) :
    verticalFoldBoundedProgram.run
        (code, (outer, arity)) =
      verticalFold outer arity code := by
  have hfull := verticalFoldMachineStep_full
    outer arity code code.boundaryFlag henough
  have hsource :
      (initialStateProgram.fanout
          originalBoundaryRowProgram).run
            (code, (outer, arity)) =
        (((outer, arity), code), code.boundaryFlag) := by
    rfl
  change
    (verticalFoldThreadedProgram.run
        ((initialStateProgram.fanout
          originalBoundaryRowProgram).run
            (code, (outer, arity)))).2 =
      verticalFold outer arity code
  rw [hsource]
  change
    (foldWords verticalFoldMachineStep
        (((outer, arity), code), code.boundaryFlag)).2 =
      verticalFold outer arity code
  rw [foldWords_eq_stateAfter]
  exact congrArg Prod.snd hfull

end SymPlGH.Diagram.RawShapeCode
