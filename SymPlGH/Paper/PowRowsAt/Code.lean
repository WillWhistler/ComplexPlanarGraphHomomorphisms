module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Code

/-!
# The synchronised power at a period `ℓ`

The number of digits `degL ℓ = mixedPrefix ℓ + 1` (four, or six when `3 ∣ ℓ`) and the exponent
`expL ℓ t` of the digit `t` of the synchronised power of Section 41.1 at a period `ℓ` of a choice with
unit diagonal (Section 43.1).
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Arithmetic

/-- **The number of digits of the synchronised power at the period `ℓ`.** -/
def degL (ℓ : ℕ) : ℕ := mixedPrefix ℓ + 1

/-- **The exponent of the digit `t`** of the synchronised power at the period `ℓ`. -/
def expL (ℓ : ℕ) (t : ℕ) : ℕ := (mixedList ℓ).getD t 1

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
