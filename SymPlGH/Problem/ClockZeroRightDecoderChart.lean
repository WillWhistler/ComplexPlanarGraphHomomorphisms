module

public import SymPlGH.Problem.Native.NativeGroupedFringeRows
public import SymPlGH.Problem.Native.NativeBlackLeafDecoderColumnRead

/-!
# The occupied chart of the clock-zero right decoder

The empty host is the first product factor. The right packet is
followed by the unit at the end of the original group list. Both
paid coordinate products retain their field scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed)
  (V : CheckerboardEncoderControl R true rc embed)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Empty" => NativePacketCut.empty R embed

/-- The right decoder at clock zero. -/
abbrev clockZeroRightDecoder (F : NativeFringeEntry sources one V) : NativeFringeEntry sources one V :=
  groupList L V V [groupList L V V [],F]

variable (F : NativeFringeEntry sources one V)

local notation "Group" => clockZeroRightDecoder L V F

/-- The clock-zero right decoder has the arity of the source. -/
theorem clockZeroRightDecoder_arity : (Group).arity = F.arity := by
  change 0+(F.arity+0) = F.arity
  exact Nat.zero_add _

/-- The actual product coordinate keeps the right packet between
the initial empty host factor and the final unit. -/
def clockZeroRightCoordinates : F.Index ≃ (Group).Index where
  toFun i := ((),i,())
  invFun i := i.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟩,i,⟨⟩⟩; rfl

local notation "Width" => clockZeroRightDecoder_arity L V F
local notation "Coord" => clockZeroRightCoordinates L V F

end SymPlGH.TwoSorted.NativeFringeEntry
