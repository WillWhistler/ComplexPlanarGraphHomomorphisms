module

public import SymPlGH.Bridge.Gadget.GadgetFactorProductMachine
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine

/-!
# Costed source-palette query after gadget elimination

The complete fold returns a certified extended-palette host with zero
foreign labels. Reinterpreting that same raw-backed word as a source
palette code changes only its proof. The official recovery TM2
then emits one valid planar source-palette query. In parallel, the finite
product TM2 emits the exact scalar correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The final source-palette certificate in the representation accepted
by the official closed-code recovery machine. -/
noncomputable def positiveFactorSourceCode
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ClosedPaletteCode P :=
  let final := positiveFactorFoldFinal
    P newLeft newRight family input
  ⟨final.code, final.plane, final.closed⟩

/-- The complete fold and zero-foreign reinterpretation supply a
standard polynomial-time source-palette code with the same bytes. -/
noncomputable def positiveFactorSourceCodeProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPaletteCode P)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (closedPaletteCodeRawBackedBitEncoding P) := by
  let positive := positiveClosedPaletteHostBitEncoding
    P newLeft newRight
  let extended := closedPalettePlaneCodeBitEncoding
    (P.palette.extend newLeft newRight)
  let anchored := prodBitEncoding positive extended
  let factors := listBitEncoding (valueBitEncoding P)
  let raw : Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPalettePlaneCode (P.palette.extend newLeft newRight))
      positive extended :=
    (projectSecond positive extended).comp
      ((projectFirst anchored factors).comp
        (positiveFactorFoldProgram P newLeft newRight family))
  let function := positiveFactorSourceCode
    P newLeft newRight family
  have houtput (input : PositiveClosedPaletteHost
      P newLeft newRight) :
      extended.encode (raw.run input) =
        (closedPaletteCodeRawBackedBitEncoding P).encode
          (function input) := by
    have hrun := positiveFactorFoldProgram_run
      P newLeft newRight family input
    change closedLabelledRawBackedBitEncoding.encode
        ((positiveFactorFoldProgram
          P newLeft newRight family).run input).1.2.code = _
    rw [hrun]
    rfl
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      id function (fun _ => rfl) houtput raw.outputSize
  · exact PolytimeComputable.transport_encoding
      id function (fun _ => rfl) houtput raw.polytime

/-- Official planar query obtained from the final source-palette code. -/
noncomputable def positiveFactorQueryProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (PlaneInput P)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    (positiveFactorSourceCodeProgram P newLeft newRight family)

end SymPlGH.Bridge
