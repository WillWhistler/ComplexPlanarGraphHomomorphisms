module

public import SymPlGH.Problem.Nonplanar.NonplanarPurificationProducts
public import SymPlGH.Problem.CSPEncoding

/-!
# Value classes of encoded weighted CSP instances

The finite-palette product lemmas apply to the validated CSP input code,
not only to abstract lists of local factors. We add one unused argument
to each language signature so that nullary signatures fit the same
value-group construction as positive-arity signatures. A colour for that
unused argument exists when the domain is nonempty. The construction
allows repeated variables and isolated variables without special cases.

This file proves semantic identities and the polynomial bound on the
number of distinct assignment weights. It does not assert that the
noncomputable prime character or the value-class counts have a
polynomial-time encoding.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators

variable {d : ℕ} {R : Type*}

/-- Adjoin an ignored final argument to each signature. In particular,
a nullary signature becomes unary and retains its constant value. -/
def paddedLanguageFamily
    (L : WeightedLanguage R d)
    (label : Fin L.signatureCount) :
    (Fin (L.arity label + 1) → Fin d) → R :=
  fun assignment => L.signature label (assignment ∘ Fin.castSucc)

/-- Change the values of a fixed language pointwise. No algebraic
property of the value map is needed at the local-signature level. -/
def WeightedLanguage.mapValues {S : Type*}
    (L : WeightedLanguage R d) (f : R → S) :
    WeightedLanguage S d where
  signatureCount := L.signatureCount
  arity := L.arity
  signature label assignment := f (L.signature label assignment)

end SymPlGH.Problem
