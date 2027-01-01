module

public import SymPlGH.Paper.Section14WireSystemTrees
public import SymPlGH.Paper.Section14StepsTransportRealisable
public import SymPlGH.Paper.Section14StepsDiagReadout

/-!
# The diagonal readouts are realisable (Section 14.4, law (B6) at the system)

For a displacement wire `𝕄 = W 𝒜` of a side, framed by the projection onto it, the map `x ↦ (conj X_g(x, x))_g`
from the colour wire to `𝕄` is realisable: the copying tensor of the colour into the matrices of the colour wire,
followed by the adjoint of the basis of `𝕄` (`conjDiag_realisable`). Its complex conjugate, the map
`x ↦ (X_g(x, x))_g` from the colour wire to `𝕄^∨`, is realisable as well (`diag_realisable`): the diagonal readout of
`𝕄`, a linear form on `𝕄`, is realisable as a vector on `𝕄^∨`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsDisplacementFrame
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

/-- The matrix `x ↦ (conj X_g(x, x))_g`. -/
def conjDiagMat {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A) :
    Matrix (Fin r) (Fin q) ℂ := Matrix.of fun g x => star (basis N g x x)

theorem conjDiagMat_eq {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A) :
    conjDiagMat N = (dispBasis N)ᴴ * coordinateCopy (C := Fin q) := by
  ext g x
  simp only [conjDiagMat, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dispBasis, coordinateCopy,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun b _ => by
    rw [ite_eq_right_iff]; intro h; exact absurd (Prod.ext_iff.mp h).1 ha) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [ite_eq_right_iff]; intro h; exact absurd (Prod.ext_iff.mp h).2 hb) (by simp)]
  simp

/-- **The conjugate diagonal is realisable**: the map `x ↦ (conj X_g(x, x))_g` from the colour wire to the
displacement wire. -/
theorem conjDiag_realisable [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) :
    Realisable (controlWire D c) (dispFrame (controlWire D c) N proj) (conjDiagMat N) := by
  have cp := controlWire_copy D c
  have e1 : (controlWire D c).matricesWord = Fin.append (controlWire D c).word (controlWire D c).word := by
    unfold FramedWire.matricesWord; rw [controlWire_dualWord]
  have e2 : (controlWire D c).matricesChart =
      orderedProductChart (controlWire D c).chart (controlWire D c).chart := by
    unfold FramedWire.matricesChart; rw [controlWire_dualChart]
  have cp' : coordinateCopy (C := Fin q) ∈ D.neutralCodeMapBank (controlWire D c).word
      (controlWire D c).matricesWord (controlWire D c).chart (controlWire D c).matricesChart := by
    rw [e1, e2]; exact cp
  have b := StepsTransport.dispBasis_adj_bank (controlWire D c) N proj
  have s := D.neutralCodeMapBank_series (by convert matricesChart_iso (controlWire D c)) cp' b
  rw [conjDiagMat_eq]
  exact s

/-- **The diagonal is realisable as a vector on the dual**: the map `x ↦ (X_g(x, x))_g` from the colour wire to the
dual of the displacement wire, up to a scalar, at the currents of the legs. -/
theorem diag_scaled [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) :
    (Matrix.of fun g x => basis N g x x) ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (dispFrameC (controlWire D c) N proj).dual.word (controlCWire D c).cur
      (dispFrameC (controlWire D c) N proj).dual.cur (controlCWire D c).chart
      (dispFrameC (controlWire D c) N proj).dual.chart := by
  have h := realisable_conj c.mirror c.edge c.left c.right (conjDiag_realisable c N proj)
  unfold Realisable at h
  change _ ∈ D.neutralCodeMapBank (controlWire D c).dualWord _ (controlWire D c).dualChart _ at h
  rw [controlWire_dualWord, controlWire_dualChart] at h
  have hs := scaledBank_of_neutral D h
  have dc : (dispFrameC (controlWire D c) N proj).dual.cur = 0 := by
    funext i; simp [ChargedWire.dual, ChargedWire.dualCur, dispFrameC]
  rw [dc]
  have e : (conjDiagMat N).map star = Matrix.of fun g x => basis N g x x := by
    ext g x; simp [conjDiagMat]
  rw [← e]
  exact hs

/-- **The conjugate diagonal, up to a scalar**, as a map from the colour wire to the displacement wire. -/
theorem conjDiag_scaled [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) :
    conjDiagMat N ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (dispFrameC (controlWire D c) N proj).word (controlCWire D c).cur
      (dispFrameC (controlWire D c) N proj).cur (controlCWire D c).chart
      (dispFrameC (controlWire D c) N proj).chart :=
  scaledBank_of_neutral D (conjDiag_realisable c N proj)

end SymPlGH.Paper.StepsSystemBV
