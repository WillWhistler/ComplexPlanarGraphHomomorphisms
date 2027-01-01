module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldReceiptRead
public import SymPlGH.Problem.FixedLocalLedgerGroup

/-!
# Pay the saved decoder in the common exact field ledger

The chronological receipt addresses a fixed finite table. Its
field payment can be included in the same ledger as the other
native coupon coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open scoped NumberField

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR) (offset : ℕ)

local notation "Menu" => NativeFoldedDecoder.menuProgram (sources := sources) (one := one) left right offset
local notation "Reader" => checkerboardOpenFoldReceiptReadProgram (sources := sources) (one := one) left right offset
local notation "K" => P.field.K

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

end SymPlGH.Record
