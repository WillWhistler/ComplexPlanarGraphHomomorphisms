module

public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine

/-!
# Public next-round and recovery machines for adaptive GH reductions

The public input parser and query serializer connect a fixed-field
structured adaptive reduction to the challenge's exact words. The recovery
machine prints the challenge's natural-number code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable (F : ExactFieldPresentation)
variable {source : List Bool → ℕ}
variable {oracle : PlaneGraphInput → F.K}

/-- The structured next-round program computes the same function on the
GH challenge's public input and output encodings. -/
theorem StructuredAdaptiveFiniteQuery.publicGHNext_polytime
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source oracle) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F))
      (encodeOption (encodeList encodePlaneGraphInput))
      reduction.next) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime F
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput reduction.nextProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore structuredGHOption_to_public_polytime
  have hrun : reduction.nextProgram.run = reduction.next :=
    funext reduction.nextProgram_run
  simpa [Function.comp_def, id, hrun] using hpublic

/-- The structured recovery program computes the same natural-valued
function on the GH challenge's public history word. -/
theorem StructuredAdaptiveFiniteQuery.publicGHRecovery_polytime
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source oracle) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F))
      encodeNat reduction.recover) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime F
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput reduction.recoveryProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨naturalToStatementPolytimeWitness⟩
  have hrun : reduction.recoveryProgram.run = reduction.recover :=
    funext reduction.recoveryProgram_run
  have hnat : SymPlGH.Statement.encodeNat =
      PlanarCounting.Statement.encodeNat := rfl
  rw [hnat] at hpublic
  simpa [Function.comp_def, id, hrun] using hpublic

end SymPlGH.GHStatement
