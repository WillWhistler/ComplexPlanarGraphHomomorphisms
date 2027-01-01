module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhasePolarMatrixCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseUnaryRowCorrect

/-!
# Uniform full-support affine phase evaluation on encoded planar CSPs

Fixed local scalar and quadratic tables yield a single standard-TM2
packet printer from the physical numeric CSP word. Its scalar, full
polar matrix and unary phase row agree exactly with the canonical
global quadratic packet on checked sources. The supplied exact field
presentation and fourth root then feed the Gaussian
evaluator. The planar-incidence witness is part of the encoded source
word, although this arithmetic algorithm does not inspect it.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)

/-- On every checked numeric source, the standard-TM2 printer emits
the canonical full-support affine phase packet exactly. -/
theorem fixedAffinePhasePacketProgram_checked
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (fixedAffinePhasePacketProgram P language tables).run code =
      tables.canonicalPacket P language code hwell := by
  rw [fixedAffinePhasePacketProgram_run,
    fixedAffineAllScalarsProgram_checked
      P language tables code hwell,
    fixedAffineGlobalPolarMatrixProgram_checked
      P language tables code hwell,
    fixedAffineGlobalUnaryPhaseRowProgram_checked
      P language tables code hwell]
  rfl

end SymPlGH.Bridge
