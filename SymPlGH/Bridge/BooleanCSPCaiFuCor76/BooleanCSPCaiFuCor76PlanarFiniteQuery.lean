module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76SourceProgram

/-!
# One encoded planar Cai–Fu Corollary 7.6 query

The printed query is a certified fixed-language planar incidence
source. A source-paid scalar power corrects the one target partition
function value back to the exceptional source value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPCaiFuCor76PlanarFiniteQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76PlanarFiniteQuery

/-- Erase the complete incidence code while retaining the already
checked numeric exceptional CSP. -/
noncomputable def caiFuCor76SourceCheckedProgram
    (P : Presentation 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      (CheckedRawCSP (caiFuCor76ExceptionalLanguage (K := P.K)))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      (checkedRawCSPBitEncoding
        (caiFuCor76ExceptionalLanguage (K := P.K))) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
  let raw := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  exact raw.certifyOutput (by
    intro input
    exact input.property.wellFormed)

/-- The checked source program keeps the underlying instance. -/
@[simp] theorem caiFuCor76SourceCheckedProgram_run_val
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K))) :
    ((caiFuCor76SourceCheckedProgram P).run input).val =
      input.val.1 := rfl

/-- Costed inverse scalar correction, reading the original number
of ternary rows from its physical source input. -/
noncomputable def caiFuCor76PlanarRecoveryProgram
    (P : Presentation 2) (scale : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)) × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuCor76ExceptionalLanguage (K := P.K)))
        P.bitEncoding)
      P.bitEncoding := by
  let sourceEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P (caiFuCor76ExceptionalLanguage (K := P.K))
  let source := projectFirst sourceEncoding P.bitEncoding
  let answer := projectSecond sourceEncoding P.bitEncoding
  let checked := (caiFuCor76SourceCheckedProgram P).comp source
  exact (scaleCheckedCSPAnswerProgram P
    (caiFuCor76ExceptionalLanguage (K := P.K)) scale).comp
      (checked.fanout answer)

/-- The planar recovery program multiplies the answer by `scale` to the number of constraints. -/
@[simp] theorem caiFuCor76PlanarRecoveryProgram_run
    (P : Presentation 2) (scale : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
    (answer : P.K) :
    (caiFuCor76PlanarRecoveryProgram P scale).run
      (input, answer) =
        scale ^ input.val.1.constraints.length * answer := by
  simp [caiFuCor76PlanarRecoveryProgram]

end SymPlGH.Bridge
