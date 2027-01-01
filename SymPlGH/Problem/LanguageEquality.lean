module

public import SymPlGH.Problem.Nonplanar.NonplanarFrame

/-!
# Finite nonplanar languages with equality

Adding the binary equality function uses one new canonical label. This
keeps equality explicit when comparing nonplanar finite type with planar
palette gadgets. It does not identify the two finiteness predicates.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {F : Type*} [Field F] {d : ℕ}

/-- The binary equality weight on the fixed finite domain. -/
def equalitySignature :
    Signature F d 2 :=
  fun assignment =>
    if assignment 0 = assignment 1 then 1 else 0

/-- Append equality as one further label of a finite weighted language. -/
def WeightedLanguage.withEquality
    (language : WeightedLanguage F d) :
    WeightedLanguage F d where
  signatureCount := language.signatureCount + 1
  arity := Fin.snoc language.arity 2
  signature := by
    intro label
    cases label using Fin.lastCases with
    | cast old =>
        simpa only [Fin.snoc_castSucc] using
          language.signature old
    | last =>
        simpa only [Fin.snoc_last] using
          (equalitySignature (F := F) (d := d))

/-- Adding equality keeps the arities of the old signatures. -/
@[simp]
theorem WeightedLanguage.withEquality_arity_old
    (language : WeightedLanguage F d)
    (label : Fin language.signatureCount) :
    language.withEquality.arity label.castSucc =
      language.arity label := by
  simp [WeightedLanguage.withEquality]

/-- The added equality signature has arity two. -/
@[simp]
theorem WeightedLanguage.withEquality_arity_last
    (language : WeightedLanguage F d) :
    language.withEquality.arity
        (Fin.last language.signatureCount) = 2 := by
  simp [WeightedLanguage.withEquality]

/-- Adding an equality keeps the old signatures. -/
theorem WeightedLanguage.withEquality_signature_old
    (language : WeightedLanguage F d)
    (label : Fin language.signatureCount) :
    HEq (language.withEquality.signature label.castSucc)
      (language.signature label) := by
  simp [WeightedLanguage.withEquality]

/-- The last signature of the extended language is the equality. -/
theorem WeightedLanguage.withEquality_signature_last
    (language : WeightedLanguage F d) :
    HEq (language.withEquality.signature
      (Fin.last language.signatureCount))
      (equalitySignature (F := F) (d := d)) := by
  simp [WeightedLanguage.withEquality]

/-- Realizability is unchanged by transporting both the arity and the
dependent signature along an equality. -/
theorem NonplanarRealizable.of_heq
    (language : WeightedLanguage F d)
    {firstArity secondArity : ℕ}
    {first : Signature F d firstArity}
    {second : Signature F d secondArity}
    (harity : firstArity = secondArity)
    (hsignature : HEq first second)
    (hrealizable : NonplanarRealizable language
      firstArity first) :
    NonplanarRealizable language secondArity second := by
  cases harity
  have heq : first = second := eq_of_heq hsignature
  cases heq
  exact hrealizable

/-- Every original generator remains an actual generator after equality
is appended as the final label. -/
theorem NonplanarRealizable.withEquality_generator_old
    (language : WeightedLanguage F d)
    (label : Fin language.signatureCount) :
    NonplanarRealizable language.withEquality
      (language.arity label) (language.signature label) := by
  have hary := language.withEquality_arity_old label
  have hsig := language.withEquality_signature_old label
  have hg := NonplanarRealizable.generator
    (L := language.withEquality) label.castSucc
  exact NonplanarRealizable.of_heq
    language.withEquality hary hsig hg

/-- Every old weighted-constraint gadget remains realizable after the
language is extended by equality. -/
theorem NonplanarRealizable.withEquality_of_old
    (language : WeightedLanguage F d)
    {arity : ℕ} {value : (Fin arity → Fin d) → F}
    (hvalue : NonplanarRealizable language arity value) :
    NonplanarRealizable language.withEquality arity value := by
  induction hvalue with
  | generator label =>
      exact NonplanarRealizable.withEquality_generator_old
        language label
  | one arity =>
      exact NonplanarRealizable.one arity
  | mul hfirst hsecond ihfirst ihsecond =>
      exact NonplanarRealizable.mul ihfirst ihsecond
  | reindex hvalue index ih =>
      exact NonplanarRealizable.reindex ih index
  | sumLast hvalue ih =>
      exact NonplanarRealizable.sumLast ih

end SymPlGH.Problem
