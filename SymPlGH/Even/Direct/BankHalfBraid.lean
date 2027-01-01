module

public import SymPlGH.Even.Direct.BankCodePassage
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Problem.Native.NativeSaturatedHalfBraid

/-!
# The half-braid of two code passages through a bank current

See Section 14: the passages of two codes through a current of a bank are the
restrictions of the matrix cables of their probe placements through the strand of the bank; a placed exchange of the
two codes is a half-braid with the two matrix cables on the matrix host (the five-rail braid), and the half-braid
restricts to the current, the current being saturated under both cables.

* `NativeBankShoreData.restrictedProbeHalfBraid`: the half-braid of the restricted passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (Bk : NativeBankShoreData C)
  {p : Fin a → Bool} {q : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **Two code passages through a bank current form a half-braid with the exchange of the codes**
(Section 14, at the payload `I`): for probe placements `U`, `V` of two codes through
the strand of the bank and a placed exchange `X` of the codes, the restrictions of the matrix cables to
the carried atom chart of a current `x` satisfy the half-braid with `X`. -/
theorem restrictedProbeHalfBraid (x : Bk.Label)
    (U : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side p J)
    (V : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side q K)
    (X : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding p q J K)
    (finiteFive : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour (fiveRailWord p q (neutralChannelWord side))
      (fiveRailWord p q (neutralChannelWord side)))).Finite) :
    ProbeHalfBraid X.exchange
      (restrictProbePassage (C.carriedAtomProbeChart x.selected.representative Bk.root) U.matrixPassage)
      (restrictProbePassage (C.carriedAtomProbeChart x.selected.representative Bk.root) V.matrixPassage) := by
  let M := x.selected
  let W := M.representative
  let control := Bk.control
  have complete := control.complete
  have finite := Bk.finiteHost
  have e (i j) := D.presentation.field.complexEmbedding.injective ((control.edge i j).trans (control.compatible _).symm)
  have lft (m i) := D.presentation.field.complexEmbedding.injective ((control.left m i).trans (control.compatible _).symm)
  have rgt (m i) := D.presentation.field.complexEmbedding.injective ((control.right m i).trans (control.compatible _).symm)
  obtain ⟨L, lRead⟩ := U.exists_nativeMatrixProbe complete control.wire control.wireScale control.readWire
  obtain ⟨N, nRead⟩ := V.exists_nativeMatrixProbe complete control.wire control.wireScale control.readWire
  have lLive := U.matrixPlacementScale_ne_zero control.wireScale.ne_zero
  have nLive := V.matrixPlacementScale_ne_zero control.wireScale.ne_zero
  have imageU := U.matrixProbe_image_saturated C complete finite
    (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos M.channel
    (C.carriedCurrent_absorption W) L _ lLive lRead control.mirror control.conjugate control.compatible e lft rgt
  have imageV := V.matrixProbe_image_saturated C complete finite
    (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos M.channel
    (C.carriedCurrent_absorption W) N _ nLive nRead control.mirror control.conjugate control.compatible e lft rgt
  have chart := (C.carriedCurrent_fullRank Bk.root W M.iso M.coiso).2
  have vIso := C.carriedAtomProbeChart_isometry W M.iso M.coiso Bk.root
  have ambient := D.native_matrix_probe_half_braid U V X complete control.wire control.wireScale
    control.wireScale.ne_zero control.readWire L N _ _ lLive nLive lRead nRead control.mirror
    control.edge control.left control.right finiteFive
  exact ambient.restrict_mixedProbeImages _ _ vIso chart imageU imageV

end SymPlGH.TwoSorted.NativeBankShoreData
