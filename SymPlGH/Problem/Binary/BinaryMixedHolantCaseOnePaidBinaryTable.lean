module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePaidUnaryTable
public import SymPlGH.Problem.Binary.BinaryLowDegreeMatrixStep

/-!
# Paid ordered binary table for a case-one roster vertex

Only arity-two signatures retain a non-unary interaction in CFGW
case. Their complete ordered two-colour matrices form a fixed
finite table, selected by the literal public vertex label. Every
other label returns the identity matrix as a total default.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePaidBinaryTable := SymPlGH.natBitEncoding
abbrev KMatrix (E : ExactFieldPresentation) :=
  Matrix (Fin 2) (Fin 2) E.K

/-- Fixed ordered two-port table, with identity as the total value
outside the binary roster entries. -/
def binaryMixedCaseOneBinaryMatrixAtLabel
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (label : ℕ) : KMatrix E :=
  if hlabel : label < roster.length then
    let signature := roster.get ⟨label, hlabel⟩
    if signature.arity = 2 then
      fun first second => signature.table
        (fun ordered => if ordered.val = 0 then first else second)
    else 1
  else 1

/-- All legal labels are already fixed finite keys. -/
noncomputable def binaryMixedCaseOneBinaryMatrixTableProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    Program ℕ (KMatrix E) N_binaryMixedHolantCaseOnePaidBinaryTable
      (binaryTransferMatrixBits (binaryMixedHolantValueCodec E)) :=
  fixedFiniteValueTableProgram N_binaryMixedHolantCaseOnePaidBinaryTable
    (binaryTransferMatrixBits (binaryMixedHolantValueCodec E))
    (List.range roster.length)
    (binaryMixedCaseOneBinaryMatrixAtLabel E roster) 1

/-- The public graph/label word and physical half-edge ID print the
label of its endpoint, then select the exact fixed binary matrix. -/
noncomputable def binaryMixedCaseOnePhysicalBinaryMatrixProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    Program (BinaryMixedHolantRaw × ℕ) (KMatrix E)
      (SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePaidBinaryTable)
      (binaryTransferMatrixBits (binaryMixedHolantValueCodec E)) :=
  (binaryMixedCaseOneBinaryMatrixTableProgram E roster).comp
    ((projectFirst N_binaryMixedHolantCaseOnePaidBinaryTable N_binaryMixedHolantCaseOnePaidBinaryTable).comp binaryMixedPhysicalLocalKeyProgram)

/-- The binary table program writes the ordered binary table of a case-one roster vertex. -/
@[simp] theorem binaryMixedCaseOnePhysicalBinaryMatrixProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (raw : BinaryMixedHolantRaw) (port : ℕ) :
    (binaryMixedCaseOnePhysicalBinaryMatrixProgram E roster).run
      (raw, port) =
        (binaryMixedCaseOneBinaryMatrixTableProgram E roster).run
          (binaryMixedPhysicalLocalKey raw port).1 := by
  simp [binaryMixedCaseOnePhysicalBinaryMatrixProgram]

end SymPlGH.GHStatement
