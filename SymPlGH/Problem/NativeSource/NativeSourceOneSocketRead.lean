module

public import SymPlGH.Problem.NativeSource.NativeSourceOneFixedCoupons
public import SymPlGH.Problem.NativeSource.NativeSourceOneClosedRead
public import SymPlGH.Problem.NativeSource.NativeSourceOneTensorEncoding
public import SymPlGH.Problem.NativeSource.NativeSourceOneEmptyPacket

/-!
# The source-one cut of a split or cup

The original rectangle keeps its measured input and output contour.
Its independently encoded output sockets supply exactly the two
factors in its paid physical table, in the original socket order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneEncoding

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n m k : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {lc rc : I ↪ Fin l ⊕ Fin r} {U : Type}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one a b c d t : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {w : Fin k → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent} {g : Fin k → R.PortCurrent}
  {A : NativeMarkedSourcePacket source a b u p X} {B : NativeMarkedSourcePacket source b c v q Y}
  {T : NativeMarkedSourcePacket source d t w g Z}
  (leftHost : CheckerboardEncoderControl R false lc embed)
  (rightHost : CheckerboardEncoderControl R true rc embed)

local notation "Colour" => Fin l ⊕ Fin r

/-- The inclusion of the actual occupied tensor is the ordered
product of the two ambient socket inclusions. -/
theorem tensor_ambientInclusion (A₁ : NativeSourceOneEncoding one A) (B₁ : NativeSourceOneEncoding one B) :
    (A₁.tensor leftHost rightHost B₁).ambientInclusion =
      orderedProductChart A₁.ambientInclusion B₁.ambientInclusion := by
  unfold ambientInclusion
  change (orderedProductChart A₁.encoded.cut.chart B₁.encoded.cut.chart) *
    (A₁.inclusion ⊗ₖ B₁.inclusion) = _
  unfold orderedProductChart
  rw [Matrix.mul_kronecker_mul]
  exact (Matrix.submatrix_mul (A₁.encoded.cut.chart ⊗ₖ B₁.encoded.cut.chart)
    (A₁.inclusion ⊗ₖ B₁.inclusion) (Fin.appendEquiv A₁.arity B₁.arity).symm
    id id Function.bijective_id).symm

/-- On the two original output assignments, the combined
physical inclusion reads the individual sockets in order. -/
theorem tensor_ambientInclusion_apply (A₁ : NativeSourceOneEncoding one A) (B₁ : NativeSourceOneEncoding one B)
    (x : Fin A₁.arity → Colour) (y : Fin B₁.arity → Colour) (i : X) (j : Y) :
    (A₁.tensor leftHost rightHost B₁).ambientInclusion (Fin.append x y) (i,j) =
      A₁.ambientInclusion x i * B₁.ambientInclusion y j := by
  rw [tensor_ambientInclusion]
  change (A₁.ambientInclusion ⊗ₖ B₁.ambientInclusion)
    ((Fin.appendEquiv A₁.arity B₁.arity).symm ((Fin.appendEquiv A₁.arity B₁.arity) (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply]
  exact Matrix.kronecker_apply _ _ _ _ _ _

end SymPlGH.TwoSorted.NativeSourceOneEncoding

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.FixedCoupon

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {Kind Slot : Type} {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (T : FixedCoupon original kind)

abbrev InputArity := (original (kind T.input)).arity
abbrev OutputArity := (original (kind T.output)).arity

/-- The directed input and output socket orders partition the
actual printed contour, which reverses only the input interval. -/
def contourPosition : Fin (InputArity T) ⊕ Fin (OutputArity T) ≃ Fin (InputArity T + OutputArity T) :=
  (Fin.revPerm.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Input sockets occupy the reversed first positions of the contour. -/
@[simp] theorem contourPosition_input (i : Fin (InputArity T)) :
    T.contourPosition (.inl i) = Fin.castAdd (OutputArity T) i.rev := rfl

/-- Output sockets follow the input sockets on the contour. -/
@[simp] theorem contourPosition_output (j : Fin (OutputArity T)) :
    T.contourPosition (.inr j) = Fin.natAdd (InputArity T) j := rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster.FixedCoupon
