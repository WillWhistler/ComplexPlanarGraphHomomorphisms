module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Literal
public import SymPlGH.Paper.PowRowsAt.Code

/-!
# The palette data of the synchronised power at a period `ℓ`
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Diagram

/-- **The palette data of the synchronised power at the period `ℓ`** read from a code: the replica of the
data at the digit exponents `expL ℓ t` of the `degL ℓ` digits. -/
abbrev ordRepL (c : SheetCode) (ℓ : ℕ) (y : ℕ → ℝ) : PalData (Fin (degL ℓ) → Fin (nCls c)) :=
  repData fun t : Fin (degL ℓ) => valData c y (expL ℓ t)

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
