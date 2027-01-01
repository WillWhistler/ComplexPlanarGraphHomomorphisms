module

public import SymPlGH.Problem.ClockZeroRightDecoderChart
public import SymPlGH.Problem.Native.NativeFringeOwnCorner
public import SymPlGH.Core.FieldDecoderOwnColumns

/-!
# Own matching for the actual grouped entrance decoder

The unit factors are the paid empty wires of the initial grouped
row. The decoder's group keeps its original columns and the same
own passage on each original marked operand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Record
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

variable {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}

/-- Select the native decoder's marked own passage on the original entry. -/
def ownOperator (F : NativeFringeEntry source one host) :
    Matrix (F.Index × I) (I × F.Index) ℂ :=
  if side then F.packet.right.operator else F.packet.left.operator

/-- On an occupied original entry the adjoint decoder column is
fixed by the corresponding block, including when the column is zero. -/
def OwnDiagonal (F : NativeFringeEntry source one host) : Prop :=
  ∀ i, passageBlock F.ownOperator i i *ᵥ F.placement.decoderᴴ.col i = F.placement.decoderᴴ.col i

omit [Nonempty I] in
/-- The own-diagonal fringe entry matches its passage block on each own pair. -/
theorem own_matching (F : NativeFringeEntry source one host) (fixed : F.OwnDiagonal) (a i : I) :
    passageBlock F.ownOperator a i *ᵥ F.placement.decoderᴴ.col i =
      if a = i then F.placement.decoderᴴ.col i else 0 := by
  have blocks : CheckerboardBlockProjections F.ownOperator := by
    cases side
    · exact F.packet.left.blocks
    · exact F.packet.right.blocks
  calc
    _ = passageBlock F.ownOperator a i *ᵥ
        (passageBlock F.ownOperator i i *ᵥ F.placement.decoderᴴ.col i) := by rw [fixed i]
    _ = _ := by
      rw [Matrix.mulVec_mulVec,blocks.columnProduct]
      split
      · rename_i same
        subst a
        exact fixed i
      · rw [Matrix.zero_mulVec]

end SymPlGH.TwoSorted.NativeFringeEntry
