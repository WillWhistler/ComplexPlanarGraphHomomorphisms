module

public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster
public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Encode an ordered pair of original socket cuts

Both encoding coupons are placed at their own original sockets.
Their occupied product uses the same first and second ports,
inclusions, original field payments and chart lengths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneEncoding

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {U : Type}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one a b c : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source a b u p X} {B : NativeMarkedSourcePacket source b c v q Y}
  (leftHost : CheckerboardEncoderControl R false lc embed)
  (rightHost : CheckerboardEncoderControl R true rc embed)

/-- Independently encode the two original incidences, then use
their actual ordered payments on the product cut. -/
def tensor (E : NativeSourceOneEncoding one A) (F : NativeSourceOneEncoding one B) :
    NativeSourceOneEncoding one (A.successive leftHost rightHost B) where
  arity := E.arity + F.arity
  word := Fin.append E.word F.word
  currents := Fin.append E.currents F.currents
  Index := E.Index × F.Index
  encoded := E.encoded.successive leftHost rightHost F.encoded
  inclusion := E.inclusion ⊗ₖ F.inclusion
  write := E.write.tensor F.write
  read :=
    let G := E.read.tensor F.read
    { placed := G.placed
      scale := G.scale
      read := by rw [Matrix.conjTranspose_kronecker]; exact G.read }
  isometry := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,E.isometry,F.isometry,
      Matrix.one_kronecker_one]
  leftNatural := by
    apply (matrixCarrierNaturality_iff_block _ _ _).mpr
    exact successiveCarrierPassage_hostChart_slide E.encoded.left.operator F.encoded.left.operator
      A.left.operator B.left.operator E.inclusion F.inclusion
      ((matrixCarrierNaturality_iff_block _ _ _).mp E.leftNatural)
      ((matrixCarrierNaturality_iff_block _ _ _).mp F.leftNatural)

/-- The tensor encoding has the tensor of the two encoded cuts. -/
@[simp] theorem tensor_encodedCut (E : NativeSourceOneEncoding one A) (F : NativeSourceOneEncoding one B) :
    (E.tensor leftHost rightHost F).encoded.cut = E.encoded.cut.tensor F.encoded.cut := rfl

end SymPlGH.TwoSorted.NativeSourceOneEncoding
