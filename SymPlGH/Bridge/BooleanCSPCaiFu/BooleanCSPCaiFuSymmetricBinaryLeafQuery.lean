module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafProgramValue
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PlanarFiniteQuery

/-! # Paid one-query binary unary dressing reduction -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPCaiFuSymmetricBinaryLeafQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuSymmetricBinaryLeafQuery

/-- Costed erasure of a physical source to its checked numeric code. -/
noncomputable def caiFuBinaryNamedSourceCheckedProgram
    (P : Presentation 2) (M : Fin 2 → Fin 2 → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P (matrixLanguage M))
      (CheckedRawCSP (matrixLanguage M))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P (matrixLanguage M))
      (checkedRawCSPBitEncoding (matrixLanguage M)) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P (matrixLanguage M))
  let raw := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  exact raw.certifyOutput (by
    intro input
    exact input.property.wellFormed)

/-- The checked source program keeps the underlying instance. -/
@[simp] theorem caiFuBinaryNamedSourceCheckedProgram_run_val
    (P : Presentation 2) (M : Fin 2 → Fin 2 → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P (matrixLanguage M)) :
    ((caiFuBinaryNamedSourceCheckedProgram P M).run input).val =
      input.val.1 := rfl

/-- Read the original binary row count and multiply one answer by
the inverse projective scalar, using the shared costed TM2 circuit. -/
noncomputable def caiFuBinaryNamedPowerRecoveryProgram
    (P : Presentation 2) (x y z scalar b : P.K) (k : Fin 3) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)))
        P.bitEncoding)
      P.bitEncoding := by
  let sourceEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P (matrixLanguage (caiFuBinaryDressedMatrix x y z b k))
  let source := projectFirst sourceEncoding P.bitEncoding
  let answer := projectSecond sourceEncoding P.bitEncoding
  let checked :=
    (caiFuBinaryNamedSourceCheckedProgram P
      (caiFuBinaryDressedMatrix x y z b k)).comp source
  exact (scaleCheckedCSPAnswerProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b k))
    (scalar ^ (2 * k.val))⁻¹).comp (checked.fanout answer)

/-- The named power recovery program multiplies the answer by `(scalar ^ (2 * k))⁻¹` to the number
    of constraints. -/
@[simp] theorem caiFuBinaryNamedPowerRecoveryProgram_run
    (P : Presentation 2) (x y z scalar b : P.K) (k : Fin 3)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)))
    (answer : P.K) :
    (caiFuBinaryNamedPowerRecoveryProgram P x y z scalar b k).run
      (input, answer) =
      ((scalar ^ (2 * k.val))⁻¹) ^ input.val.1.constraints.length *
        answer := by
  simp [caiFuBinaryNamedPowerRecoveryProgram]

end SymPlGH.Bridge
