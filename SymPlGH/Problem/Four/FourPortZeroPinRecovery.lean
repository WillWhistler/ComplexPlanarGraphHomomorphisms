module

public import SymPlGH.Problem.Four.FourPortZeroPinConstant
public import SymPlGH.Problem.ZeroPinCoefficientBits
public import SymPlGH.Problem.RootPrefixCappedRecovery
public import SymPlGH.Problem.BooleanCSPNumericIncidenceSize

/-!
# Recover the original two-symbol value from exact power coefficients

The coefficient and degree bounds use the actual numeric source word.
The power coefficients are given in ascending order in the same field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom PlanarHom.CoefficientListAlgebra
open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open scoped BigOperators Classical

variable {K : Type}

/-- The degree bound counts one tick for every input scope entry. -/
theorem raw_zero_pin_port_count (lang : WeightedLanguage K 2) (input : RawInstance)
    (well : input.WellFormed lang.toIndexedArityFamily) :
    (∑ c, (input.denoteWeighted lang well).arity c) = input.scopeEntryCount := by
  have count := input.numericBooleanIncidenceWire_card lang well
  rw [booleanIncidenceWire_card] at count
  change Fintype.card (Fin input.variableCount) + (∑ c, (input.denoteWeighted lang well).arity c) = _ at count
  simpa only [Fintype.card_fin, Nat.add_right_inj] using count

variable (P : Presentation 2) {d : ℕ} (basis : Module.Basis (Fin d) ℚ P.K)

end SymPlGH.SheetSelector
