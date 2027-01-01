module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.RationalSimplexWitnessProgram
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# Costed normalized rational LP witness check

The input carries rational coefficient rows, their right-hand side,
and a candidate vector. The program accepts exactly when the vector
is nonnegative, has total mass one, and solves every equality row.
All three checks use the physical framed input word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedLPWitnessProgram.Q := ratBitEncoding
open RationalNormalizedLPWitnessProgram
abbrev RationalNormalizedLPWitnessProgram.QL := listBitEncoding Q
abbrev RationalNormalizedLPWitnessProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedLPWitnessProgram.System := prodBitEncoding QLL QL
abbrev RationalNormalizedLPWitnessProgram.Input := prodBitEncoding System QL

/-- Decide whether a supplied rational vector solves a normalized
nonnegative equality system. -/
noncomputable def rationalNormalizedLPWitnessProgram :
    Program ((List (List ℚ) × List ℚ) × List ℚ)
      Bool Input boolBitEncoding := by
  let system := projectFirst System QL
  let vector := projectSecond System QL
  let rows := (projectFirst QLL QL).comp system
  let rhs := (projectSecond QLL QL).comp system
  let product := rationalMatrixVectorProgram.comp
    (rows.fanout vector)
  let equations := (equalFramedLists Q).comp
    (product.fanout rhs)
  let simplex := rationalSimplexWitnessProgram.comp vector
  exact andBoolProgram.comp (equations.fanout simplex)

/-- The witness check accepts exactly when the vector solves the system and is a probability
    vector. -/
@[simp] theorem rationalNormalizedLPWitnessProgram_run
    (rows : List (List ℚ)) (rhs vector : List ℚ) :
    rationalNormalizedLPWitnessProgram.run
      ((rows, rhs), vector) =
      ((rationalMatrixVectorProgram.run (rows, vector) == rhs) &&
        rationalSimplexWitnessProgram.run vector) := by
  simp [rationalNormalizedLPWitnessProgram]

end SymPlGH.Complexity.Structured
