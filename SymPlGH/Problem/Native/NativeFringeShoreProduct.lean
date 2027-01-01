module

public import SymPlGH.Problem.NativeField.NativeFieldFringePlacement
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSealedReturn
public import SymPlGH.Problem.Native.NativeBankCarrier
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages

/-!
# Group two signed fringes at their original shore

The two paid decoders meet at the original coordinate product.
Both input cuts remain intact, and their opposite passage
squares give the square for the grouped decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedCheckerboardWrapper SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker BigOperators

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y U : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r}

local notation "Id" => (1 : Matrix I I ℂ)
local notation "product" => (coordinateCopy (C := I))ᴴ

/-- The physical coordinate product is the adjoint of the
original paid COPY on the same control. -/
def CheckerboardEncoderControl.paidProduct {side : Bool} {col : I ↪ Fin l ⊕ Fin r}
    (C : CheckerboardEncoderControl R side col embed) :
    (C.hostPacketCut.tensor C.hostPacketCut).PaidMap C.hostPacketCut product where
  placed := (checkerboardControlCopy C).adjoint C.mirror
  scale := C.wireScale^2
  read := by
    rw [table_map_adjoint _ _ _ C.edge C.left C.right,table_map_checkerboardControlCopy]
    have involution (s : P.field.K) : star (embed (C.conjugate s)) = embed s := by
      simp only [C.compatible,star_star]
    rw [Matrix.conjTranspose_smul,involution]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    have gauge : (C.hostPacketCut.tensor C.hostPacketCut).multiplier C.hostPacketCut (C.wireScale^2) =
        embed ((C.wireScale : P.field.K)^2) := by
      change (embed ((C.wireScale^2 : P.field.Kˣ) : P.field.K) * ((1/(1*1) : ℂˣ) : ℂ)) = _
      simp
    rw [gauge]
    rfl

private theorem forwardProduct_of_reverseBlocks (S : Matrix (I × I) (I × I) ℂ)
    (iso : Sᴴ*S = 1) (coiso : S*Sᴴ = 1) (reverse : CheckerboardBlockProjections Sᴴ) :
    S * (Id ⊗ₖ product) = (product ⊗ₖ Id) * successiveCarrierPassage S S := by
  let W := successiveCarrierPassage S S
  have backward : Sᴴ * (product ⊗ₖ Id) = (Id ⊗ₖ product) * Wᴴ := by
    rw [show Wᴴ = successiveCablePassage Sᴴ Sᴴ from successiveCarrierPassage_adjoint S S]
    exact (matrixPassNatural_copyProduct_iff Sᴴ).mpr reverse.rowProduct
  have wIso : Wᴴ * W = 1 := (successiveCarrierPassage_unitary S S iso coiso iso coiso).1
  calc
    _ = S * ((Id ⊗ₖ product) * Wᴴ) * W := by
      rw [Matrix.mul_assoc S,Matrix.mul_assoc (Id ⊗ₖ product),wIso,Matrix.mul_one]
    _ = _ := by
      rw [← backward,← Matrix.mul_assoc S,coiso,Matrix.one_mul]

variable [Nonempty I]

/-- The original source and its physical mirror each take the
same-shore coordinate product through the opposite passage. -/
theorem checkerboardSourceCrossing_productNaturality {H : Matrix I I ℂ} (hadamard : H.IsHadamard) :
    let S := checkerboardSourceCrossing H
    (S * (Id ⊗ₖ product) = (product ⊗ₖ Id) * successiveCarrierPassage S S) ∧
      (Sᴴ * (Id ⊗ₖ product) = (product ⊗ₖ Id) * successiveCarrierPassage Sᴴ Sᴴ) := by
  intro S
  have reverse : CheckerboardBlockProjections Sᴴ := by
    rw [show Sᴴ = checkerboardSourceCrossing Hᴴ from (checkerboardSourceCrossing_conjTranspose H).symm]
    exact checkerboardSourceCrossing_blocks hadamard.conjTranspose
  obtain ⟨iso,coiso⟩ := checkerboardSourceCrossing_unitary hadamard
  refine ⟨forwardProduct_of_reverseBlocks S iso coiso reverse,
    forwardProduct_of_reverseBlocks Sᴴ ?_ ?_ ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]; exact coiso
  · rw [Matrix.conjTranspose_conjTranspose]; exact iso
  · rw [Matrix.conjTranspose_conjTranspose]
    exact checkerboardSourceCrossing_blocks hadamard

namespace NativeFringePlacement

variable {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source one one u p X} {B : NativeMarkedSourcePacket source one one v q Y}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- Multiply the two paid decoders on their common original
shore, with the two signed words in their original order. -/
def group {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}
    (F : NativeFringePlacement A H) (G : NativeFringePlacement B H) :
    NativeFringePlacement (A.successive L V B) H := by
  let S := if side then (checkerboardSourceCrossing (source one).matrix)ᴴ
    else checkerboardSourceCrossing (source one).matrix
  let a := if side then A.left.operator else A.right.operator
  let b := if side then B.left.operator else B.right.operator
  let f := F.decoder ⊗ₖ G.decoder
  have copyLaw : S * (Id ⊗ₖ product) = (product ⊗ₖ Id) * successiveCarrierPassage S S := by
    have productLaw := checkerboardSourceCrossing_productNaturality (source one).hadamard
    cases side
    · exact productLaw.1
    · exact productLaw.2
  have feed : successiveCarrierPassage S S * (Id ⊗ₖ f) = (f ⊗ₖ Id) * successiveCarrierPassage a b := by
    have first : S * (Id ⊗ₖ F.decoder) = (F.decoder ⊗ₖ Id) * a := F.square
    have second : S * (Id ⊗ₖ G.decoder) = (G.decoder ⊗ₖ Id) * b := G.square
    rw [matrixCarrierNaturality_iff_block] at first second ⊢
    exact fun i j => successiveCarrierPassage_hostChart_slide S S a b F.decoder G.decoder first second i j
  have law : S * (Id ⊗ₖ (product*f)) = ((product*f) ⊗ₖ Id) * successiveCarrierPassage a b := by
    have into : Id ⊗ₖ (product*f) = (Id ⊗ₖ product) * (Id ⊗ₖ f) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    have out : (product*f) ⊗ₖ Id = (product ⊗ₖ Id) * (f ⊗ₖ Id) := by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [into,← Matrix.mul_assoc,copyLaw,Matrix.mul_assoc,feed,← Matrix.mul_assoc,← out]
  have balance : ∑ i, (Fin.append p q) i = 0 := by
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,F.balanced,G.balanced,zero_add]
  refine ⟨balance,product*f,(F.paid.tensor G.paid).series H.paidProduct,?_⟩
  cases side <;> exact law

end NativeFringePlacement
end SymPlGH.TwoSorted
