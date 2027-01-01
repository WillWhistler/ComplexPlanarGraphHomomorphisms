module

public import SymPlGH.Problem.BlackFace.BlackFaceFineSiteLedger
public import SymPlGH.Problem.BlackFace.BlackFacePeriodicScaleMenu

/-!
# Checkerboard scale readers from finite residue tables

The root lookup uses the printed arm count, one greater than the
remaining-work index. The split lookup uses its work index directly.
Original marks already occur in the actual coupons and contribute
no additional normalization to the scale reader.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open scoped Classical

/-- Read one fixed coefficient at its cyclic index. -/
def checkerboardCyclicScaleAt {K : Type*} {period : ℕ} (positive : 0 < period)
    (scales : Fin period → K) (n : ℕ) : K :=
  scales ⟨n % period,Nat.mod_lt _ positive⟩

variable {l r : ℕ} {P : Presentation l r}
    {period : ℕ} (positive : 0 < period)

abbrev codec := P.field.toValueCodecPresentation

variable (roots splits : Fin period → (codec (P := P)).K) (unit arm : (codec (P := P)).K)

variable {R : ResiduePalette P} {side : Bool} {grade leaf : R.PortCurrent}
    {D : CheckerboardSiteCouponMenu R side false grade leaf}
    (T : FineSiteRead D)

variable (input : SeededCheckerboardInput P)

end SymPlGH.Record
