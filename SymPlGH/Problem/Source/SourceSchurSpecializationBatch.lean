module

public import SymPlGH.Problem.SupportedSchurFeature
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Joint Schur specialization in a typed fixed-field language

A finite family of supported integer features can be evaluated at
independently chosen nonzero field values. Sampling from a supplied
fixed positive power of a source label uses positive multiples of
that power. Each new label inherits only permitted endpoint or
vertex tags. The source language allows arbitrary vertex degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- The first and squared positive bases of the cap test. -/
def twoFourBase (K : Type) [Field K] [CharZero K] (i : Fin 2) : Kˣ :=
  if i = 0 then Units.mk0 (2 : K) (by norm_num) else Units.mk0 (4 : K) (by norm_num)

/-- The first two-four base value is two. -/
@[simp]
theorem twoFourBase_zero (K : Type) [Field K] [CharZero K] :
    (twoFourBase K 0 : K) = 2 := by
  simp [twoFourBase]

/-- The two-four base at 1 is 4. -/
@[simp]
theorem twoFourBase_one (K : Type) [Field K] [CharZero K] :
    (twoFourBase K 1 : K) = 4 := by
  simp [twoFourBase]

end SymPlGH.TwoSorted

namespace PlanarHom.Complexity.MixedCode

open SymPlGH.TwoSorted
open PlanarHom.FiniteLanguageAliases

variable {Q W K : Type} [Field K] [Algebra ℚ K]
variable {q dimension bt ut domainTypes : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

end PlanarHom.Complexity.MixedCode
