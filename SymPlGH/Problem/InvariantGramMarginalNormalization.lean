module

public import SymPlGH.Problem.InvariantGramMarginalProgram
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Fixed-scalar normalization of first-coordinate marginals

A source instance using `scalar` times the first-coordinate marginal
is evaluated by one checked query over the original table. The source
constraint frames pay for the exponent in the exact field answer
conversion.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {K : Type*} [Field K] {d n : ℕ}

/-- A one-table language using a fixed scalar times the first-coordinate
marginal. -/
def scaledMarginalOneLanguage
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K) :
    WeightedLanguage K d where
  signatureCount := 1
  arity := fun _ => n
  signature := fun _ row => scalar * Problem.nonplanarSumFirst f row

/-- Checked codes for the normalized marginal language. -/
abbrev ScaledMarginalCheckedCode
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K) :=
  RawInstance.CheckedInstance
    (scaledMarginalOneLanguage scalar f).toIndexedArityFamily

/-- The original-table query generated from a checked normalized
marginal source. -/
def scaledMarginalCheckedQuery
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K)
    (source : ScaledMarginalCheckedCode scalar f) :
    OriginalCheckedCode f :=
  ⟨source.val.expandMarginal,
    source.val.expandMarginal_wellFormed f source.property⟩

/-- The checked query printer also accepts a normalized-marginal
source; its arity family is the same as the unnormalized one. -/
noncomputable def scaledMarginalCheckedQueryProgram
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K) :
    Program (ScaledMarginalCheckedCode scalar f) (OriginalCheckedCode f)
      (RawInstance.checkedComplexityBitEncoding
        (scaledMarginalOneLanguage scalar f).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (originalOneLanguage f).toIndexedArityFamily) :=
  expandMarginalCheckedProgram f

/-- `scaledMarginalCheckedQueryProgram` computes `scaledMarginalCheckedQuery`. -/
@[simp] theorem scaledMarginalCheckedQueryProgram_run
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K)
    (source : ScaledMarginalCheckedCode scalar f) :
    (scaledMarginalCheckedQueryProgram scalar f).run source =
      scaledMarginalCheckedQuery scalar f source := rfl

abbrev InvariantGramMarginalNormalization.RawSource := RawInstance.complexityBitEncoding
open InvariantGramMarginalNormalization
abbrev InvariantGramMarginalNormalization.C := RawConstraint.bitEncoding
abbrev InvariantGramMarginalNormalization.CList := listBitEncoding C
abbrev InvariantGramMarginalNormalization.U := unaryNatBitEncoding

/-- Erase a checked normalized source to its identical raw bit word. -/
noncomputable def scaledMarginalRawProgram
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K) :
    Program (ScaledMarginalCheckedCode scalar f) RawInstance
      (RawInstance.checkedComplexityBitEncoding
        (scaledMarginalOneLanguage scalar f).toIndexedArityFamily)
      RawSource := by
  let sourceEncoding := RawInstance.checkedComplexityBitEncoding
    (scaledMarginalOneLanguage scalar f).toIndexedArityFamily
  have hpoly : PolytimeComputable sourceEncoding RawSource
      (fun source : ScaledMarginalCheckedCode scalar f => source.val) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : ScaledMarginalCheckedCode scalar f => source.val)
      (function := fun source : ScaledMarginalCheckedCode scalar f => source.val)
      (raw := (Program.identity RawSource).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The raw program returns the underlying instance. -/
@[simp] theorem scaledMarginalRawProgram_run
    (scalar : K) (f : (Fin (n + 1) → Fin d) → K)
    (source : ScaledMarginalCheckedCode scalar f) :
    (scaledMarginalRawProgram scalar f).run source = source.val := rfl

/-- Raise a fixed scalar to the physically represented number of
constraint occurrences, then multiply one exact oracle answer. -/
noncomputable def scaledMarginalRecoverProgram
    (P : Presentation d)
    (scalar : P.K) (f : (Fin (n + 1) → Fin d) → P.K) :
    Program (ScaledMarginalCheckedCode scalar f × P.K) P.K
      (prodBitEncoding
        (RawInstance.checkedComplexityBitEncoding
          (scaledMarginalOneLanguage scalar f).toIndexedArityFamily)
        P.bitEncoding)
      P.bitEncoding := by
  let A := RawInstance.checkedComplexityBitEncoding
    (scaledMarginalOneLanguage scalar f).toIndexedArityFamily
  let I := prodBitEncoding A P.bitEncoding
  let source := projectFirst A P.bitEncoding
  let answer := projectSecond A P.bitEncoding
  let raw := (scaledMarginalRawProgram scalar f).comp source
  let fields := rawMarginalSourceFieldsProgram.comp raw
  let items := (projectSecond U CList).comp fields
  let count := (framedListLengthUnary C).comp items
  let markers := unaryMarkers.comp count
  let scalarValue : Program _ P.K I P.bitEncoding :=
    constant I P.bitEncoding scalar
  let power := P.fieldPowerMarkersProgram.comp
    (scalarValue.fanout markers)
  exact P.multiplicationProgram.comp (power.fanout answer)

/-- The recovery program multiplies the answer by the scalar raised to the number of constraints. -/
@[simp] theorem scaledMarginalRecoverProgram_run
    (P : Presentation d)
    (scalar : P.K) (f : (Fin (n + 1) → Fin d) → P.K)
    (source : ScaledMarginalCheckedCode scalar f)
    (answer : P.K) :
    (scaledMarginalRecoverProgram P scalar f).run
        (source, answer) =
      scalar ^ source.val.constraints.length * answer := by
  simp [scaledMarginalRecoverProgram, unaryMarkers]

end SymPlGH.Problem.CSP
