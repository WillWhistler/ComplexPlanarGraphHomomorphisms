module

public import SymPlGH.Problem.Spectator.SpectatorExpandedOpenValue
public import SymPlGH.Problem.Spectator.SpectatorTaggedProgram
public import SymPlGH.Problem.Spectator.SpectatorExpandedEncoding
public import SymPlGH.Reduction.StructuredFiniteQueryComposition

/-!
# Costed equivalence with the official spectator palette

The instance mapping is a recoding of each existing mark occurrence.
The answer recovery either multiplies or divides by the independently
computed positive spectator factor in the original exact field.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical

noncomputable section

variable {l r period : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev ValueBits := valueBitEncoding P.field.toValueCodecPresentation
private abbrev TagBits (period : ℕ) := SymPlGH.TwoSorted.CyclicTaggedInput.bits R period

end
end SymPlGH.TwoSorted.Spectator
