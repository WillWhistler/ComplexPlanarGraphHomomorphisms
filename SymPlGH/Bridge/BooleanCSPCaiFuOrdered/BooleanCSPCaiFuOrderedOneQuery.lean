module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPhysicalPacketProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMaskedEndpointTable
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordOriginalPortLift
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Paid single query for the ordered parity-row path

The actual query uses only the fixed right palette. Its value is a
known scalar power times the selected original occurrence's virtual
two-port table flip. The scalar exponent is printed by the same
physical compiler and paid for by the selected source row degree.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

private abbrev N := natBitEncoding

/-- The reciprocal scalar power uses physical unary markers paid for
by the selected source row's framed ports. -/
noncomputable def caiFuOrderedInversePowerProgram
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuOrderedPathRequest P.palette.right) P.K
      (caiFuOrderedPathRequestBitEncoding P.palette.right)
      P.bitEncoding :=
  P.fieldPowerMarkersProgram.comp
    ((constant (caiFuOrderedPathRequestBitEncoding P.palette.right)
      P.bitEncoding scalar⁻¹).fanout
      (caiFuOrderedChordMarkersProgram P scalar binaryLabel htable))

/-- The inverse power program returns the inverse scalar to the number of inserted chords. -/
@[simp] theorem caiFuOrderedInversePowerProgram_run
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedPathRequest P.palette.right) :
    (caiFuOrderedInversePowerProgram P scalar binaryLabel htable).run
      request = scalar⁻¹ ^
        caiFuOrderedRequestChordCount P.palette.right request := by
  simp [caiFuOrderedInversePowerProgram]

/-- Scalar correction of the one returned physical closed value. -/
noncomputable def caiFuOrderedRecoveryProgram
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuOrderedPathRequest P.palette.right × P.K) P.K
      (prodBitEncoding
        (caiFuOrderedPathRequestBitEncoding P.palette.right)
        P.bitEncoding) P.bitEncoding := by
  let Source := caiFuOrderedPathRequestBitEncoding P.palette.right
  let source : Program _ (CaiFuOrderedPathRequest P.palette.right)
      (prodBitEncoding Source P.bitEncoding) Source :=
    projectFirst Source P.bitEncoding
  let answer : Program _ P.K (prodBitEncoding Source P.bitEncoding)
      P.bitEncoding := projectSecond Source P.bitEncoding
  exact P.multiplicationProgram.comp
    (((caiFuOrderedInversePowerProgram P scalar binaryLabel htable).comp
      source).fanout answer)

/-- The ordered recovery program recovers the value from the answer. -/
@[simp] theorem caiFuOrderedRecoveryProgram_run
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedPathRequest P.palette.right)
    (answer : P.K) :
    (caiFuOrderedRecoveryProgram P scalar binaryLabel htable).run
      (request, answer) =
      scalar⁻¹ ^ caiFuOrderedRequestChordCount P.palette.right request *
        answer := by
  simp [caiFuOrderedRecoveryProgram]

end SymPlGH.Bridge
