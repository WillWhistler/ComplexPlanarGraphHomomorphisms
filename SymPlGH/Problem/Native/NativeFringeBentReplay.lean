module

public import SymPlGH.Problem.NativeField.NativeFieldFringePlacement
public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart
public import SymPlGH.Problem.Native.NativeFringePassageCube

/-!
# Replay and close the original signed stem

The old right word is used once for the stem passage. Its
genuine dual is the first input of the new left decoder. The
same old ports and their currents survive in each interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker BigOperators

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y U : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {root : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source root root u p X}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "I[" D "]" => (1 : Matrix D D ℂ)

/-- Apply the actual old passage and cap the first two word
intervals. The original source cube and the genuine signed
cap retain the opposite square for the new paid decoder. -/
def leftAfter (F : NativeFringePlacement A L) (B : NativeMarkedSourcePacket source root root v q Y) :
    NativeFringePlacement (B.dual.successive L V (A.successive L V B)) L := by
  let S := checkerboardSourceCrossing (source root).matrix
  let a := A.right.operator
  let b := B.right.operator
  let through := B.left.operator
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
    have slide : successiveCarrierPassage b S * (I[I] ⊗ₖ through) =
        (through ⊗ₖ I[I]) * successiveCarrierPassage S b := B.cube.leftPassage_natural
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
  let paid := (F.paid.tensor (NativePacketCut.PaidMap.identity B.cut)).series (B.left.paid L)
  let cap := B.cut.genuineCap V
  refine ⟨balanced,closePairedStartMatrix carry (pairingRow I[Y]),paid.closePairedStart cap,?_⟩
  exact closePairedStartMatrix_natural B.right.mate.operator b S (successiveCarrierPassage a b)
    carry (pairingRow I[Y]) moveNatural B.right.genuineCap_forward

end SymPlGH.TwoSorted.NativeFringePlacement
