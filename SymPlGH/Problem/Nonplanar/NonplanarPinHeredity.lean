module

public import SymPlGH.Problem.LanguageEquality

/-!
# A shared pin parameter for nonplanar realization

Adding one unary pin at a fixed state does not create new projective
types when equality is already realizable. Every function realized
with that pin is the restriction at the pinned state of one function
over the original language with one additional *shared* external
variable. The shared variable represents all uses of the pin, even
inside arbitrary summation and variable-identification gadgets.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {F : Type*} [Field F] {d : ℕ}

/-- The unary indicator of one specified domain state. -/
def pinSignature (state : Fin d) : Signature F d 1 :=
  fun assignment => if assignment 0 = state then 1 else 0

/-- Append one unary pin to a finite weighted language. -/
def WeightedLanguage.withPin
    (language : WeightedLanguage F d) (state : Fin d) :
    WeightedLanguage F d where
  signatureCount := language.signatureCount + 1
  arity := Fin.snoc language.arity 1
  signature := by
    intro label
    cases label using Fin.lastCases with
    | cast old =>
        simpa only [Fin.snoc_castSucc] using language.signature old
    | last =>
        simpa only [Fin.snoc_last] using
          (pinSignature (F := F) state)

/-- Adding a pin keeps the arity of every old label. -/
@[simp] theorem WeightedLanguage.withPin_arity_old
    (language : WeightedLanguage F d) (state : Fin d)
    (label : Fin language.signatureCount) :
    (language.withPin state).arity label.castSucc =
      language.arity label := by
  simp [WeightedLanguage.withPin]

/-- The added pin label has arity one. -/
@[simp] theorem WeightedLanguage.withPin_arity_last
    (language : WeightedLanguage F d) (state : Fin d) :
    (language.withPin state).arity
      (Fin.last language.signatureCount) = 1 := by
  simp [WeightedLanguage.withPin]

/-- Adding a pin keeps the old signatures. -/
theorem WeightedLanguage.withPin_signature_old
    (language : WeightedLanguage F d) (state : Fin d)
    (label : Fin language.signatureCount) :
    HEq ((language.withPin state).signature label.castSucc)
      (language.signature label) := by
  simp [WeightedLanguage.withPin]

/-- The last signature of the language with a pin is the pin. -/
theorem WeightedLanguage.withPin_signature_last
    (language : WeightedLanguage F d) (state : Fin d) :
    HEq ((language.withPin state).signature
        (Fin.last language.signatureCount))
      (pinSignature (F := F) state) := by
  simp [WeightedLanguage.withPin]

/-- Every old generator stays available after appending the pin. -/
theorem NonplanarRealizable.withPin_generator_old
    (language : WeightedLanguage F d) (state : Fin d)
    (label : Fin language.signatureCount) :
    NonplanarRealizable (language.withPin state)
      (language.arity label) (language.signature label) := by
  exact NonplanarRealizable.of_heq (language.withPin state)
    (language.withPin_arity_old state label)
    (language.withPin_signature_old state label)
    (NonplanarRealizable.generator
      (L := language.withPin state) label.castSucc)

/-- The newly appended pin is itself an actual generator. -/
theorem NonplanarRealizable.withPin_pin
    (language : WeightedLanguage F d) (state : Fin d) :
    NonplanarRealizable (language.withPin state) 1
      (pinSignature (F := F) state) := by
  exact NonplanarRealizable.of_heq (language.withPin state)
    (language.withPin_arity_last state)
    (language.withPin_signature_last state)
    (NonplanarRealizable.generator
      (L := language.withPin state)
      (Fin.last language.signatureCount))

/-- Every old nonplanar gadget remains available after adjoining one
pin; the arity and table are unchanged. -/
theorem NonplanarRealizable.withPin
    (language : WeightedLanguage F d) (state : Fin d)
    {arity : ℕ} {value : (Fin arity → Fin d) → F}
    (hvalue : NonplanarRealizable language arity value) :
    NonplanarRealizable (language.withPin state) arity value := by
  induction hvalue with
  | generator label =>
      exact NonplanarRealizable.withPin_generator_old language state label
  | one arity =>
      exact NonplanarRealizable.one arity
  | mul hfirst hsecond ihFirst ihSecond =>
      exact NonplanarRealizable.mul ihFirst ihSecond
  | reindex hfirst index ih =>
      exact NonplanarRealizable.reindex ih index
  | sumLast hfirst ih =>
      exact NonplanarRealizable.sumLast ih

end SymPlGH.Problem
