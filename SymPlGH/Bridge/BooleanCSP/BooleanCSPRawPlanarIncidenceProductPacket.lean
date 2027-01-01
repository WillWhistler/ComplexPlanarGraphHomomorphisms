module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceProductFP
public import SymPlGH.Problem.BooleanCSPUnaryProductFactorization
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Semantic packet for unary product Boolean CSPs

The local product decomposition determines a scalar and two weights
per CSP variable. Their product of two-point sums is the partition
value by the finite factorization theorem. A separate source-paid
printer must emit this packet from the numeric CSP code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- A fixed choice of unary tensor factors for every language label.
It is equivalent to the pointwise existential membership predicate,
but exposes fixed data needed by a uniform packet printer. -/
structure FixedLanguageUnaryTensorData where
  scalar : Fin language.signatureCount → P.K
  factor : (label : Fin language.signatureCount) →
    Fin (language.arity label) → Fin 2 → P.K
  signature_eq : ∀ (label : Fin language.signatureCount)
      (assignment : Fin (language.arity label) → Fin 2),
    language.signature label assignment =
      scalar label * ∏ port, factor label port (assignment port)

/-- A fixed product-language membership proof chooses one factor
table per fixed label. This choice is independent of source instances. -/
noncomputable def FixedLanguageUnaryTensorData.ofMember
    (hmember : FixedLanguageUnaryTensorProduct P language) :
    FixedLanguageUnaryTensorData P language where
  scalar label := Classical.choose (hmember label)
  factor label := Classical.choose (Classical.choose_spec (hmember label))
  signature_eq label assignment :=
    Classical.choose_spec
      (Classical.choose_spec (hmember label)) assignment

/-- Unary tensor data for a language witnesses that the language is a unary tensor product. -/
theorem FixedLanguageUnaryTensorData.member
    (data : FixedLanguageUnaryTensorData P language) :
    FixedLanguageUnaryTensorProduct P language := by
  intro label
  exact ⟨data.scalar label, data.factor label,
    data.signature_eq label⟩

/-- The local fixed-language factor tables pulled back to the
denoted numeric CSP's constraint occurrences. -/
noncomputable def FixedLanguageUnaryTensorData.instanceFactorization
    (data : FixedLanguageUnaryTensorData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    UnaryProductFactorization (code.denoteWeighted language hwell) where
  scalar constraint := data.scalar (code.labelAt hwell constraint)
  factor constraint := data.factor (code.labelAt hwell constraint)
  signature_eq constraint assignment :=
    data.signature_eq (code.labelAt hwell constraint) assignment

/-- The semantic source packet, including one explicit pair for each
variable in numeric order. It is defined on checked codes and does
not claim a bit-machine implementation. -/
noncomputable def FixedLanguageUnaryTensorData.semanticPacket
    (data : FixedLanguageUnaryTensorData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    P.K × List (P.K × P.K) :=
  let problem := code.denoteWeighted language hwell
  let factors := data.instanceFactorization P language code hwell
  (∏ constraint : problem.Constraint, factors.scalar constraint,
    List.ofFn fun vertex : Fin code.variableCount =>
      (factors.variableWeight problem vertex 0,
        factors.variableWeight problem vertex 1))

/-- The semantic packet has one entry per variable. -/
@[simp] theorem FixedLanguageUnaryTensorData.semanticPacket_length
    (data : FixedLanguageUnaryTensorData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (data.semanticPacket P language code hwell).2.length =
      code.variableCount := by
  simp only [FixedLanguageUnaryTensorData.semanticPacket,
    List.length_ofFn]

/-- The remaining implementation resource is a single uniform
standard-TM2 printer of the mathematically determined scalar and
variable-weight packet. Exactness is required only for checked codes;
the total machine's malformed-input output is unrestricted. -/
structure FixedLanguageUnaryProductPacketPrinter
    (data : FixedLanguageUnaryTensorData P language) where
  program : Program RawInstance (P.K × List (P.K × P.K))
    RawInstance.complexityBitEncoding
    (prodBitEncoding P.bitEncoding
      (listBitEncoding
        (prodBitEncoding P.bitEncoding P.bitEncoding)))
  exact : ∀ (code : RawInstance)
      (hwell : code.WellFormed language.toIndexedArityFamily),
    program.run code = data.semanticPacket P language code hwell

end SymPlGH.Bridge
