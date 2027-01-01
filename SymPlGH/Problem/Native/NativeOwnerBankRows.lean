module

public import SymPlGH.Problem.Native.NativeOwnerBankChart
public import SymPlGH.Problem.FixedBankCurrentProduct
public import SymPlGH.Problem.FixedBankCurrentInterchange

/-!
# Attach the marked bank rows to the occupied objects

The genuine adjoint product and interchange are the expansion
maps of the bank. Their occupied coefficients are the previously
checked matrices, now read as maps of the two-site corner objects.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {embed : P.field.K →+* ℂ}
  {side probeSide : Bool} {colour probeColour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount

private theorem orderedProductChart_scaled {J K : Type}
    (d : ℂ) (A : Matrix (Fin 2 → Colour) J ℂ) (B : Matrix (Fin 2 → Colour) K ℂ) :
    orderedProductChart (d • A) (d • B) = (d*d) • orderedProductChart A B := by
  unfold orderedProductChart
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

/-- The genuine reflected product on the selected original cuts. -/
def NativeBankShoreData.bankProductAdjointPlacement (a b c : D.Label) :
    Placement R (.tensor .site .site) (.tensor (.tensor .site .site) (.tensor .site .site)) :=
  let X := bankCut side
  ⟨X,X.pair X,(C.markedBankCurrentProduct D.control a.selected b.selected c.selected).adjoint
    D.control.mirror⟩

/-- The analytic multiplier in the normalized product charts. -/
def NativeBankShoreData.bankProductAdjointMultiplier (weight : P.field.Kˣ) : ℂ :=
  let α := C.codeAtomLength D.root
  embed (D.control.conjugate (weight : P.field.K)) * ((α*α)*α)

set_option backward.isDefEq.respectTransparency.types false in
/-- The read of the original product at the normalized physical cuts. -/
theorem NativeBankShoreData.bankProductAdjoint_fullRead
    (left right : D.Label) (a b c : PlacedCheckerboardSource R side probeSide colour probeColour embed)
    (H : BankCurrentProduct C D.control D.root D.classes left right a b c) :
    MixedMatrixCategory.read (normalized R embed (D.bankProductAdjointPlacement left right H.output)
      (D.bankProductAdjointMultiplier H.scale)) =
      ((D.labelChart left).2.tensor (D.labelChart right).2).matrix * H.productᴴ *
        (D.labelChart H.output).2.matrixᴴ := by
  let J := C.physicalCarriedAtomChart left.selected.representative D.root
  let K := C.physicalCarriedAtomChart right.selected.representative D.root
  let L := C.physicalCarriedAtomChart H.output.selected.representative D.root
  let G := C.markedBankCurrentProduct D.control left.selected right.selected H.output.selected
  let α := C.codeAtomLength D.root
  let s := embed (D.control.conjugate (H.scale : P.field.K))
  let w := D.bankProductAdjointMultiplier H.scale
  have real : star α = α := Complex.conj_ofReal _
  have live : α ≠ 0 := C.atomChartLength_live D.root
  have wLive : w ≠ 0 := mul_ne_zero
    ((map_ne_zero embed).mpr ((map_ne_zero D.control.conjugate).mpr H.scale.ne_zero))
    (mul_ne_zero (mul_ne_zero live live) live)
  have scaled (T : NativeBasedCurrentPlacement C D.root D.classes) :
      C.unnormalizedPhysicalAtomChart T.representative D.root =
        α • C.physicalCarriedAtomChart T.representative D.root := Matrix.mul_smul _ _ _
  have marked : (G.adjoint D.control.mirror).table.map embed =
      w • (orderedProductChart J K * H.productᴴ * Lᴴ) := by
    have physical := H.read.2
    change (G.adjoint D.control.mirror).table.map embed = s •
      (orderedProductChart (C.unnormalizedPhysicalAtomChart left.selected.representative D.root)
          (C.unnormalizedPhysicalAtomChart right.selected.representative D.root) *
        H.productᴴ * (C.unnormalizedPhysicalAtomChart H.output.selected.representative D.root)ᴴ) at physical
    rw [scaled left.selected, scaled right.selected, scaled H.output.selected] at physical
    change _ = s • (orderedProductChart (α • J) (α • K) * H.productᴴ * (α • L)ᴴ) at physical
    rw [physical, orderedProductChart_scaled, Matrix.conjTranspose_smul, real,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    simp only [w, s, α, NativeBankShoreData.bankProductAdjointMultiplier, mul_assoc]
  let X := bankCut side
  let g := D.bankProductAdjointPlacement left right H.output
  have full := placedRead_of_charts R embed g L (orderedProductChart J K) H.productᴴ w wLive marked
  change MixedMatrixCategory.read (normalized R embed g w) =
    (orderedProductChart J K).submatrix ((X.pair X).numbering Colour) id * H.productᴴ *
      (L.submatrix (X.numbering Colour) id)ᴴ at full
  rw [orderedProductChart_numbering (l := l) (r := r) X X J K] at full
  exact full

/-- The exact categorical expansion of a marked current
product is its checked normalized adjoint. -/
theorem exists_placedBankProductRead
    (left right : D.Label) (a b c : PlacedCheckerboardSource R side probeSide colour probeColour embed)
    (H : BankCurrentProduct C D.control D.root D.classes left right a b c) :
    ∃ f : (D.labelChart H.output).1 ⟶ (D.labelChart left).1 ⊗ (D.labelChart right).1,
      (show Matrix (Atom × Atom) Atom ℂ from
        (D.labelChart H.output).2.read ((D.labelChart left).2.tensor (D.labelChart right).2) f) =
        H.productᴴ := by
  let g := D.bankProductAdjointPlacement left right H.output
  let s := D.bankProductAdjointMultiplier H.scale
  let U := (D.labelChart H.output).2
  let V := (D.labelChart left).2.tensor (D.labelChart right).2
  exact ⟨Chart.place g s, U.read_place V g s H.productᴴ (D.bankProductAdjoint_fullRead left right a b c H)⟩

variable {L : NativeUniformCodeModel R false colour embed}
  {N : NativeUniformCodeModel R true probeColour embed}

/-- Keep the original right and left slots of the reflected transport. -/
def bankInterchangeAdjointPlacement
    (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
    (left : DL.Label) (right : DR.Label)
    (a : PlacedCheckerboardSource R false true colour probeColour embed)
    (H : BankCurrentInterchange L N DL.control DR.control left right a) :
    Placement R (.tensor (.tensor .site .site) (.tensor .site .site))
      (.tensor (.tensor .site .site) (.tensor .site .site)) :=
  let X := bankCut false
  let Y := bankCut true
  ⟨Y.pair X,X.pair Y,H.placed.adjoint DR.control.mirror⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The read of the reflected interchange in the original normalized cuts. -/
theorem bankInterchangeAdjoint_fullRead
    (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
    (left : DL.Label) (right : DR.Label)
    (a : PlacedCheckerboardSource R false true colour probeColour embed)
    (H : BankCurrentInterchange L N DL.control DR.control left right a) :
    MixedMatrixCategory.read (normalized R embed (bankInterchangeAdjointPlacement DL DR left right a H)
      (embed (DR.control.conjugate (H.scale : P.field.K)))) =
      ((DL.labelChart left).2.tensor (DR.labelChart right).2).matrix * H.forwardᴴ *
        ((DR.labelChart H.output).2.tensor (DL.labelChart left).2).matrixᴴ := by
  let J := L.physicalCarriedAtomChart left.selected.representative DL.root
  let K := N.physicalCarriedAtomChart right.selected.representative DR.root
  let T := N.physicalCarriedAtomChart H.output.selected.representative DR.root
  let s := embed (DR.control.conjugate (H.scale : P.field.K))
  let X := bankCut false
  let Y := bankCut true
  let g := bankInterchangeAdjointPlacement DL DR left right a H
  have full := placedRead_of_charts R embed g (orderedProductChart T J) (orderedProductChart J K)
    H.forwardᴴ s ((map_ne_zero embed).mpr ((map_ne_zero DR.control.conjugate).mpr H.scale.ne_zero)) H.read.2
  change MixedMatrixCategory.read (normalized R embed g s) =
    (orderedProductChart J K).submatrix ((X.pair Y).numbering Colour) id * H.forwardᴴ *
      ((orderedProductChart T J).submatrix ((Y.pair X).numbering Colour) id)ᴴ at full
  rw [orderedProductChart_numbering (l := l) (r := r) X Y J K,
    orderedProductChart_numbering (l := l) (r := r) Y X T J] at full
  exact full

/-- The marked cross-shore map has its actual adjoint on the
source-one bank objects, in their original left and right order. -/
theorem exists_placedBankInterchangeRead
    (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
    (left : DL.Label) (right : DR.Label)
    (a : PlacedCheckerboardSource R false true colour probeColour embed)
    (H : BankCurrentInterchange L N DL.control DR.control left right a) :
    ∃ f : (DR.labelChart H.output).1 ⊗ (DL.labelChart left).1 ⟶
        (DL.labelChart left).1 ⊗ (DR.labelChart right).1,
      ((DR.labelChart H.output).2.tensor (DL.labelChart left).2).read
        ((DL.labelChart left).2.tensor (DR.labelChart right).2) f = H.forwardᴴ := by
  let g := bankInterchangeAdjointPlacement DL DR left right a H
  let s := embed (DR.control.conjugate (H.scale : P.field.K))
  let U := (DR.labelChart H.output).2.tensor (DL.labelChart left).2
  let V := (DL.labelChart left).2.tensor (DR.labelChart right).2
  exact ⟨Chart.place g s, U.read_place V g s H.forwardᴴ
    (bankInterchangeAdjoint_fullRead DL DR left right a H)⟩

end SymPlGH.TwoSorted
