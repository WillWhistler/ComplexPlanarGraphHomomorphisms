module

public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveInputProgram
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveCost
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine

/-!
# Public recovery machine for an adaptive reduction

The physical public pair and nested-list scanners produce exactly the
structured source/history input. The structured recovery program then
prints a natural number, and the natural-code machine changes
that output to the challenge's public alphabet. Every stage has a
standard-TM2 polynomial-time witness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable {source : List Bool → ℕ}
variable {oracle : PlaneInput P → P.K}

/-- The adaptive structured recovery function has the exact public
statement input and output encodings. -/
theorem StructuredAdaptiveFiniteQuery.publicRecovery_polytime
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source oracle) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput P) encodeNat reduction.recover) := by
  have hinput := adaptivePublicInput_to_framed_polytime P
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput reduction.recoveryProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨naturalToStatementPolytimeWitness⟩
  have hrun : reduction.recoveryProgram.run = reduction.recover :=
    funext reduction.recoveryProgram_run
  simpa [Function.comp_def, id, hrun] using hpublic

end SymPlGH.Bridge
