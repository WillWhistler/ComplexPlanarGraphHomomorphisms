module

public import SymPlGH.Problem.Native.NativeArchivedHostStrip
public import SymPlGH.Problem.Native.NativeFringeBentReplay
public import SymPlGH.Problem.NativePacket.NativePacketReversedPassage

/-!
# A saved strip on either shore of a decoder

The two old ends of a strip are carried on one packet, with its
genuine dual before the original decoder input. In the matrix
host this reads the same regular embedding through that strip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker BigOperators

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y U : Type}
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {root : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source root root u p X}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "I[" D "]" => (1 : Matrix D D ℂ)

/-- Read the original strip on a right decoder with the
adjoint source cube. The marked cap uses its actual dual cut. -/
def rightAfter (F : NativeFringePlacement A V) (B : NativeMarkedSourcePacket source root root v q Y) :
    NativeFringePlacement (B.dual.successive L V (A.successive L V B)) V := by
  let S := (checkerboardSourceCrossing (source root).matrix)ᴴ
  let a := A.left.operator
  let b := B.left.operator
  let through := B.right.operator
  let feed := F.decoder ⊗ₖ I[Y]
  let carry := through * feed
  have start : S * (I[I] ⊗ₖ F.decoder) = (F.decoder ⊗ₖ I[I]) * a := F.square
  have feedNatural : successiveCarrierPassage S b * (I[I] ⊗ₖ feed) =
      (feed ⊗ₖ I[I]) * successiveCarrierPassage a b := by
    rw [matrixCarrierNaturality_iff_block] at start ⊢
    exact fun i j => successiveCarrierPassage_hostChart_slide S b a b F.decoder I[Y]
      start (fun _ _ => by rw [Matrix.mul_one,Matrix.one_mul]) i j
  have moveNatural : successiveCarrierPassage b S * (I[I] ⊗ₖ carry) =
      (carry ⊗ₖ I[I]) * successiveCarrierPassage a b := by
    have square := checkerboardSourceCrossing_unitary (source root).hadamard
    have slide : successiveCarrierPassage b S * (I[I] ⊗ₖ through) =
        (through ⊗ₖ I[I]) * successiveCarrierPassage S b :=
      (B.cube.adjoint_sources square.2 square.1).leftPassage_natural
    have feedLeft : I[I] ⊗ₖ carry = (I[I] ⊗ₖ through) * (I[I] ⊗ₖ feed) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    have feedRight : carry ⊗ₖ I[I] = (through ⊗ₖ I[I]) * (feed ⊗ₖ I[I]) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [feedLeft,← Matrix.mul_assoc,slide,Matrix.mul_assoc,feedNatural,← Matrix.mul_assoc,← feedRight]
  have reversed : (∑ i : Fin m, q i.rev) = ∑ i, q i :=
    Fintype.sum_equiv Fin.revPerm _ q (fun _ => rfl)
  have balanced : ∑ i, (Fin.append (fun j => -q j.rev) (Fin.append p q)) i = 0 := by
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Finset.sum_neg_distrib,reversed,
      F.balanced,zero_add,neg_add_cancel]
  let paid := (F.paid.tensor (NativePacketCut.PaidMap.identity B.cut)).series (B.right.paid V)
  let cap := B.cut.genuineCap L
  refine ⟨balanced,closePairedStartMatrix carry (pairingRow I[Y]),paid.closePairedStart cap,?_⟩
  exact closePairedStartMatrix_natural B.left.mate.operator b S (successiveCarrierPassage a b)
    carry (pairingRow I[Y]) moveNatural B.left.genuineCap_forward

end SymPlGH.TwoSorted.NativeFringePlacement
