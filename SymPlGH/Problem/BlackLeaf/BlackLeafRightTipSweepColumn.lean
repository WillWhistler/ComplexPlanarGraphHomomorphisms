module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipSweepTape

/-!
# The paid right tip after all visited inverse passages

Each matrix entry reads the original packet at the two occupied
leaf inputs. The composed column follows the same ordered list
as the counted word instructions and closes at its original counit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner Matrix
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V
local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L
local notation "carry" => NativeHostFringeAt.rightTipAcrossFringe L V

omit [Nonempty I] in
/-- The right-arc kernel is the inverse passage at the actual
before and after inputs of the same original left leaf. -/
def RightTipSweepVisit.kernel (visit : Visit) : Matrix I I ℂ :=
  Matrix.of fun j i => visit.left.entry.packet.right.operatorᴴ (j,visit.nextInput) (visit.left.input,i)

end SymPlGH.Record
