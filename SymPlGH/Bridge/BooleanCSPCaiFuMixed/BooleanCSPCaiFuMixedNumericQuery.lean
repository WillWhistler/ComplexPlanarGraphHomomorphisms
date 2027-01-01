module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawValue
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedExceptionalCount
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness

/-!
# Costed mixed Cai–Fu numeric query

One fixed exceptional row is replaced by a fixed open CSP
witness at every source occurrence. The inverse projective scalar is
computed from the framed source word. The target is the original fixed
right language.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable {arity : ℕ}

/-- The physical selected-code row count is the semantic exceptional
occurrence count used by the paid answer correction. -/
theorem caiFuMixedRawSelectedCode_card_eq_exceptional
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    (caiFuMixedRawSelectedCode P table input).val.constraints.length =
      Fintype.card (CaiFuMixedRawExceptional P table input) := by
  simp [caiFuMixedRawSelectedCode,
    caiFuMixedRawExceptional_card_eq_filter_length]

/-- The mixed raw writer, transported to the public checked-CSP
encodings of the two fixed languages. -/
noncomputable def caiFuMixedFixedLanguageProgram
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    Program
      (CheckedRawCSP (caiFuMixedSourceLanguage P table))
      (CheckedRawCSP (languageOfList P.palette.right))
      (checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table))
      (checkedRawCSPBitEncoding (languageOfList P.palette.right)) := by
  have hrun :
      (caiFuMixedRawCheckedProgram P table W).run =
        (fun input => caiFuMixedRawCheckedCode P table input W) := by
    funext input
    exact caiFuMixedRawCheckedProgram_run P table W input
  have hbase := (caiFuMixedRawCheckedProgram P table W).polytime
  rw [hrun] at hbase
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table))
      (checkedRawCSPBitEncoding (languageOfList P.palette.right))
      (fun input => caiFuMixedRawCheckedCode P table input W) := by
    simpa [CheckedRawCSP,
      checkedRawCSPBitEncoding_eq_checkedComplexity] using hbase
  exact Program.ofPolytime _ _ _ hpoly

/-- The mixed fixed-language program computes the checked raw code. -/
@[simp] theorem caiFuMixedFixedLanguageProgram_run
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    (caiFuMixedFixedLanguageProgram P table W).run input =
      caiFuMixedRawCheckedCode P table input W := rfl

/-- One source-paid numeric standard-TM2 query removes the adjoined
symbol from a mixed fixed language when its table has a
projective OpenCSP realization over the original right language. -/
noncomputable def caiFuMixedNumericStructuredFiniteQuery
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hW : ∀ bits, W.value bits = scalar * table bits) :
    StructuredFiniteQuery
      (checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table))
      (checkedRawCSPBitEncoding (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (caiFuMixedSourceLanguage P table))
      (checkedRawCSPPartition (languageOfList P.palette.right)) :=
  ({ transformProgram := caiFuMixedFixedLanguageProgram P table W
     recoverProgram := caiFuMixedScalarRecoveryProgram P table scalar
     correct := fun input => by
       rw [caiFuMixedFixedLanguageProgram_run]
       rw [caiFuMixedScalarRecoveryProgram_run]
       rw [caiFuMixedRawCheckedCode_partition_scaled
         P table input W scalar hW]
       rw [caiFuMixedRawSelectedCode_card_eq_exceptional]
       simp [hscalar] } :
    ProgramRecovery
      (checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table))
      (checkedRawCSPBitEncoding (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (caiFuMixedSourceLanguage P table))
      (checkedRawCSPPartition (languageOfList P.palette.right))).toStructuredFiniteQuery 0

/-- The mixed numeric reduction makes the single query of the checked raw code. -/
@[simp] theorem caiFuMixedNumericStructuredFiniteQuery_queries
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hW : ∀ bits, W.value bits = scalar * table bits)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    (caiFuMixedNumericStructuredFiniteQuery
      P table W scalar hscalar hW).queries input =
      [caiFuMixedRawCheckedCode P table input W] := rfl

/-- A nonzero scaled realization of the last table eliminates that
label from adaptive checked nonplanar hardness at any ordered arity. -/
theorem caiFuMixedNumeric_structuredHard_of_realizedAppended
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (scalar : P.K) (nonzero : scalar ≠ 0)
    (actual : NonplanarRealizable (languageOfList P.palette.right) arity (fun bits => scalar * table bits))
    (hard : CheckedRawCSPStructuredTuringHard P (caiFuMixedSourceLanguage P table)) :
    CheckedRawCSPStructuredTuringHard P (languageOfList P.palette.right) := by
  obtain ⟨W, read⟩ := actual.exists_openCSPWitness
  let query := caiFuMixedNumericStructuredFiniteQuery P table W scalar nonzero (congrFun read)
  intro problem
  obtain ⟨outer⟩ := hard problem
  exact ⟨outer.compOfOracleOutputSize
    (by simpa only [checkedRawCSPBitEncoding_eq_checkedComplexity] using query) []
    (checkedRawCSP_coordinatePolynomialOutputSize P (languageOfList P.palette.right))⟩

end SymPlGH.Bridge
