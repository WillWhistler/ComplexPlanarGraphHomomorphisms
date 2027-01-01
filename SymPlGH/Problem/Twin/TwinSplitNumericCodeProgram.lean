module

public import SymPlGH.Problem.Twin.TwinSplitNumericCodeMachines

/-!
# Public numeric twin-splitting query writer

The standard TM2 writer prints the complete three-resource mixed code from
the bitized public plane-graph word. It can also run after the source-paid
removal of isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The exact numeric mixed query produced from the public graph word. -/
def publicTwinNumericMixedCode (package : TwinMomentPackage)
    (input : PlaneGraphInput) : MixedCode :=
  twinNumericMixedCode input.val.edges.length package
    (publicComputedRows input)

/-- A standard polynomial-time TM2 program emitting all four edge families
of the numeric twin-splitting query. -/
noncomputable def publicTwinNumericMixedCodeProgram
    (package : TwinMomentPackage) :
    Program PlaneGraphInput MixedCode
      publicInputBits.toFinEncoding
      MixedCode.encoding.toFinEncoding :=
  Program.ofPolytime _ _ (publicTwinNumericMixedCode package) (by
    exact publicTwinNumericMixedCode_polytime package)

/-- Running `publicTwinNumericMixedCodeProgram` on `input` returns `publicTwinNumericMixedCode
    package input`. -/
@[simp] theorem publicTwinNumericMixedCodeProgram_run
    (package : TwinMomentPackage) (input : PlaneGraphInput) :
    (publicTwinNumericMixedCodeProgram package).run input =
      publicTwinNumericMixedCode package input := rfl

/-- The same query writer after removing source isolates by a physical
source-paid program. -/
noncomputable def publicActiveTwinNumericMixedCodeProgram
    (package : TwinMomentPackage) :
    Program PlaneGraphInput MixedCode
      publicInputBits.toFinEncoding
      MixedCode.encoding.toFinEncoding :=
  (publicTwinNumericMixedCodeProgram package).comp
    publicPrintedActivePlaneInputProgram

/-- The twin numeric code program computes the twin numeric mixed code of the printed active plane
    input. -/
@[simp] theorem publicActiveTwinNumericMixedCodeProgram_run
    (package : TwinMomentPackage) (input : PlaneGraphInput) :
    (publicActiveTwinNumericMixedCodeProgram package).run input =
      publicTwinNumericMixedCode package
        (publicPrintedActivePlaneInputProgram.run input) := rfl

end SymPlGH.GHStatement
