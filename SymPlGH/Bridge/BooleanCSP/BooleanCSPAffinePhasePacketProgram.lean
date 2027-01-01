module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseUnaryRowProgram

/-!
# Source-paid fixed-language affine phase packet

The complete standard-TM2 printer combines the fixed-field scalar
product, the square global polar matrix and one mod-four unary phase
per declared variable. All loops consume physical constraint, scope,
event or unary variable-count frames. Exact agreement with the
canonical semantic packet is a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)

/-- A single uniform exact-bit program prints the scalar, full
polar table and unary phase row for the fixed local affine tables. -/
noncomputable def fixedAffinePhasePacketProgram :
    Program RawInstance (P.K × BooleanFullPhaseBranchInput)
      RawInstance.complexityBitEncoding
      (prodBitEncoding P.bitEncoding
        booleanFullPhaseBranchInputEncoding) :=
  (fixedAffineAllScalarsProgram P language tables).fanout
    ((fixedAffineGlobalPolarMatrixProgram P language tables).fanout
      (fixedAffineGlobalUnaryPhaseRowProgram P language tables))

/-- The phase packet program assembles the scalars, unary phase rows and polar matrix of a raw
    instance. -/
@[simp] theorem fixedAffinePhasePacketProgram_run
    (code : RawInstance) :
    (fixedAffinePhasePacketProgram P language tables).run code =
      ((fixedAffineAllScalarsProgram P language tables).run code,
       ((fixedAffineGlobalPolarMatrixProgram P language tables).run code,
        (fixedAffineGlobalUnaryPhaseRowProgram
          P language tables).run code)) := rfl

end SymPlGH.Bridge
