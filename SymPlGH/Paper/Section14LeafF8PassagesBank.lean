module

public import SymPlGH.Even.Direct.BankHalfBraid

/-!
# The matrix cables of the codes keep the carried atom chart of a current

The matrix cable of a probe placement of a code through the strand of a bank sends the carried atom chart of a current
of the bank into itself, block by block (the current is saturated under the cable); so every block of
the cable slides along the chart to the block of its restriction (`matrixCable_slide`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A] [Nonempty A]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (Bk : NativeBankShoreData C)
  {p : Fin a → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}

/-- **The matrix cable of a code keeps the carried atom chart of a current**: every block of the
matrix cable of a probe placement through the strand of the bank sends the range of the carried atom chart of a current
into itself. -/
theorem matrixCable_keeps (x : Bk.Label)
    (U : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side p J) (a b : A)
    (v : Fin C.split.blockCount → ℂ) :
    ∃ w : Fin C.split.blockCount → ℂ, passageBlock (mixedProbePassage U.passage U.passage) a b *ᵥ
        (C.carriedAtomProbeChart x.selected.representative Bk.root *ᵥ v) =
      C.carriedAtomProbeChart x.selected.representative Bk.root *ᵥ w := by
  let M := x.selected
  let W := M.representative
  let control := Bk.control
  have complete := control.complete
  have finite := Bk.finiteHost
  have e (i j) := D.presentation.field.complexEmbedding.injective ((control.edge i j).trans (control.compatible _).symm)
  have lft (m i) := D.presentation.field.complexEmbedding.injective ((control.left m i).trans (control.compatible _).symm)
  have rgt (m i) := D.presentation.field.complexEmbedding.injective ((control.right m i).trans (control.compatible _).symm)
  obtain ⟨L, lRead⟩ := U.exists_nativeMatrixProbe complete control.wire control.wireScale control.readWire
  have lLive := U.matrixPlacementScale_ne_zero control.wireScale.ne_zero
  have imageU := U.matrixProbe_image_saturated C complete finite
    (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos M.channel
    (C.carriedCurrent_absorption W) L _ lLive lRead control.mirror control.conjugate control.compatible e lft rgt
  have chart := (C.carriedCurrent_fullRank Bk.root W M.iso M.coiso).2
  exact mixedProbePassage_restrict_keeps _ _ chart _ _ imageU a b v

/-- **Every block of the matrix cable slides along the carried atom chart** to the block of its restriction. -/
theorem matrixCable_slide (x : Bk.Label)
    (U : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side p J) (a b : A) :
    passageBlock (mixedProbePassage U.passage U.passage) a b *
        C.carriedAtomProbeChart x.selected.representative Bk.root =
      C.carriedAtomProbeChart x.selected.representative Bk.root *
        passageBlock (restrictProbePassage (C.carriedAtomProbeChart x.selected.representative Bk.root)
          (mixedProbePassage U.passage U.passage)) a b :=
  restrictProbePassage_block_slide _
    (C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso Bk.root) _
    (fun a b v => Bk.matrixCable_keeps D x U a b v) a b

end SymPlGH.TwoSorted.NativeBankShoreData
