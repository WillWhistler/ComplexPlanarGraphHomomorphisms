module

public import SymPlGH.Problem.Spectator.SpectatorWalshQuotientValue
public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedScalarFiniteQuery

/-!
# Costed reduction to and from the four-state Walsh palette
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P} (positive : 0 < period)

local notation "Expanded" => expandedResidue R period positive
local notation "Physical" => expandedPresentation R period
local notation "Quotient" => walshResidue (R := R) positive
local notation "SpinTable" => walshPresentation R period

private abbrev ValueBits := valueBitEncoding P.field.toValueCodecPresentation

def SpectatorWalshQuotientQueries.numericGraphProgram {a b : ℕ} {Q : Presentation a b} (T : ResiduePalette Q) :
    Program (ResidueInput T) GraphCode (residueInputBits T) graphNumericEncoding :=
  (PlaneInput.publicToNumericProgram.comp (fieldedGraphProgram Q)).restrictInput (predicate := T.Law)
open SpectatorWalshQuotientQueries

@[simp] theorem numericGraphProgram_run {a b : ℕ} {Q : Presentation a b}
    (T : ResiduePalette Q) (input : ResidueInput T) :
    (numericGraphProgram T).run input = input.val.graph.val := by
  change PlaneInput.publicToNumericProgram.run ((fieldedGraphProgram Q).run input.val) = input.val.graph.val
  rw [fieldedGraphProgram_run]
  rfl

end SymPlGH.TwoSorted.Spectator
