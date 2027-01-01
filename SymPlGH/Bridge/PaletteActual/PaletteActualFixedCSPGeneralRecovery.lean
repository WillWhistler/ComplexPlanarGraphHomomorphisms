module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPGeneralScalarProduct
public import SymPlGH.Bridge.PaletteActual.PaletteActualProjectiveWordRecovery

/-!
# Bare-source recovery for general positive-width CSP words

Given an exact oracle answer for an actual diagonal word, one
standard TM2 recomputes the nonzero projective factor directly from
the original public CSP instance and divides it out. Repeated
variable occurrences need no extra scalar certificate in the input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `(source, answer)` to `answer /
    (publicGeneralInstanceScalarProductProgram P L routeUnit curlUnit).run source`. -/
noncomputable def publicGeneralInstanceRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (routeUnit curlUnit : P.Kˣ) :
    Program (PublicGeneralInstanceInput L × P.K) P.K
      (prodBitEncoding (publicGeneralInstanceInputBitEncoding L)
        P.bitEncoding) P.bitEncoding := by
  let S := publicGeneralInstanceInputBitEncoding L
  let Input := prodBitEncoding S P.bitEncoding
  let source : Program _ _ Input S := projectFirst S P.bitEncoding
  let answer : Program _ _ Input P.bitEncoding :=
    projectSecond S P.bitEncoding
  let scalar := (publicGeneralInstanceScalarProductProgram P L
    routeUnit curlUnit).comp source
  exact P.divisionProgram.comp (answer.fanout scalar)

/-- The recovery program divides the answer by the instance scalar product. -/
@[simp] theorem publicGeneralInstanceRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (routeUnit curlUnit : P.Kˣ)
    (source : PublicGeneralInstanceInput L)
    (answer : P.K) :
    (publicGeneralInstanceRecoveryProgram P L
      routeUnit curlUnit).run (source, answer) =
      answer /
        (publicGeneralInstanceScalarProductProgram P L
          routeUnit curlUnit).run source := by
  rfl

end SymPlGH.Bridge
