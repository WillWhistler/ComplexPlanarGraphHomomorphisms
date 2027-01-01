module

public import SymPlGH.Bridge.Rational.RationalPairedProjectionCupComputedRowsProgram
public import SymPlGH.Complexity.Structured.RationalRowsByColumnsProgram

/-!
# Costed projection cup rows on LP variables

The input supplies one triangle-chain column per LP variable. The
paired minor and inverse program prints the projection cup rows on
triangles; the rational row-by-column program pulls them back to
equations on the supplied variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev Q_rationalPairedProjectionCupPulledRowsProgram := ratBitEncoding
abbrev QL_rationalPairedProjectionCupPulledRowsProgram := listBitEncoding Q_rationalPairedProjectionCupPulledRowsProgram
abbrev QLL_rationalPairedProjectionCupPulledRowsProgram := listBitEncoding QL_rationalPairedProjectionCupPulledRowsProgram
abbrev N_rationalPairedProjectionCupPulledRowsProgram := natBitEncoding
abbrev NL_rationalPairedProjectionCupPulledRowsProgram := listBitEncoding N_rationalPairedProjectionCupPulledRowsProgram
abbrev U_rationalPairedProjectionCupPulledRowsProgram := listBitEncoding unitBitEncoding
abbrev Source_rationalPairedProjectionCupPulledRowsProgram := prodBitEncoding QLL_rationalPairedProjectionCupPulledRowsProgram NL_rationalPairedProjectionCupPulledRowsProgram
abbrev WithMarkers_rationalPairedProjectionCupPulledRowsProgram := prodBitEncoding Source_rationalPairedProjectionCupPulledRowsProgram U_rationalPairedProjectionCupPulledRowsProgram
abbrev EdgePair_rationalPairedProjectionCupPulledRowsProgram := prodBitEncoding N_rationalPairedProjectionCupPulledRowsProgram N_rationalPairedProjectionCupPulledRowsProgram
abbrev EdgePairs_rationalPairedProjectionCupPulledRowsProgram := listBitEncoding EdgePair_rationalPairedProjectionCupPulledRowsProgram
abbrev RationalPairedProjectionCupPulledRowsProgram.CupInput := prodBitEncoding WithMarkers_rationalPairedProjectionCupPulledRowsProgram EdgePairs_rationalPairedProjectionCupPulledRowsProgram
open RationalPairedProjectionCupPulledRowsProgram
abbrev Input_rationalPairedProjectionCupPulledRowsProgram := prodBitEncoding CupInput QLL_rationalPairedProjectionCupPulledRowsProgram

/-- Print all projection cup equations on LP variables from the
physical columns of their variable-to-chain map. -/
noncomputable def rationalPairedProjectionCupPulledRowsProgram :
    Program ((((List (List ℚ) × List ℕ) × List Unit) ×
      List (ℕ × ℕ)) × List (List ℚ))
      (List (List ℚ)) Input_rationalPairedProjectionCupPulledRowsProgram QLL_rationalPairedProjectionCupPulledRowsProgram := by
  let cupInput := projectFirst CupInput QLL_rationalPairedProjectionCupPulledRowsProgram
  let columns := projectSecond CupInput QLL_rationalPairedProjectionCupPulledRowsProgram
  let cupRows :=
    rationalPairedProjectionCupComputedRationalRowsProgram.comp
      cupInput
  exact rationalRowsByColumnsProgram.comp
    (cupRows.fanout columns)

/-- The pulled rows program computes the pulled projection rows. -/
@[simp] theorem rationalPairedProjectionCupPulledRowsProgram_run
    (cupInput : ((List (List ℚ) × List ℕ) × List Unit) ×
      List (ℕ × ℕ))
    (chainColumns : List (List ℚ)) :
    rationalPairedProjectionCupPulledRowsProgram.run
        (cupInput, chainColumns) =
      rationalRowsByColumnsProgram.run
        (rationalPairedProjectionCupComputedRationalRowsProgram.run
          cupInput, chainColumns) := by
  simp [rationalPairedProjectionCupPulledRowsProgram]

end SymPlGH.Bridge
