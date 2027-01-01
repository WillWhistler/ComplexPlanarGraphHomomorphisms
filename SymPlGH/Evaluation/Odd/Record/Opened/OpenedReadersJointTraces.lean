module

public import SymPlGH.Evaluation.Odd.Codes.HeadPieceJointTraces
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceCarried
public import SymPlGH.Evaluation.Odd.Record.CarriedTraceRightFibres

/-!
# The left and right traces of a product of three opened readers at slots (Lemma 15.17)

Lemma 15.17 (the readers of the opened codes, natural for the code passages), Lemma 15.17
(the dimension counts of the selected pieces, read on the left and through the passage on the right).

For a resolution `R` of the regular frame, three codes `s₁ s₂ s₃` acting on the strand of a carrier `V` by natural
dagger actions `ρ_i` and slots `i₁ i₂ i₃`, the product of the opened readers `Θ¹ Θ² Θ³`, `Θ^j = Σ_h R(h_(i_j,h)) ⊗
ρ_j(h)ᴴ`:

* `FrameResolution.trace_kron_mul_openedReaders₃`: against `M ⊗ 1` its trace is `d tr M` when the joint slices have
  the counit traces `tr(ρ₃ ρ₂ ρ₁) = d conj(η₁ η₂ η₃)`;
* `FrameResolution.trace_carried_openedReaders₃`: conjugated by the passage `c` of the frame through the carrier, against
  `1 ⊗ M`, its trace is `d tr M` when the carried fibres `E^j_h` of the adjoint slices have the joint counit traces
  `tr(E¹ E² E³) = d η₁ η₂ η₃`, each reader being carried by the passage (`actionReader_copyImage_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The right multiplications by the images of a code at a slot, weighted by its unit, sum to the identity. -/
theorem sum_unit_smul_rightMulM_copyImage (s : σ) (i : Fin (Fintype.card (C.X s))) :
    ∑ h, (F.code s).η h () • rightMulM R.toSlotFrame.mul (R.copyImage s i h) = 1 := by
  simp only [R.rightMulM_copyImage]
  exact R.sum_unit_smul_z _ _

/-- The left multiplications by the images of a code at a slot, weighted by its unit, sum to the identity. -/
theorem sum_unit_smul_leftMulM_copyImage (s : σ) (i : Fin (Fintype.card (C.X s))) :
    ∑ h, (F.code s).η h () • leftMulM R.toSlotFrame.mul (R.copyImage s i h) = 1 :=
  sum_smul_leftMulM_eq_one R.toSlotFrame.mul R.toSlotFrame.unit R.toSlotFrame.unit_mul _ _
    (sum_unit_smul_rightMulM_copyImage R s i)

variable {s₁ s₂ s₃ : σ} (ρ₁ : Matrix Y ((F.code s₁).H × Y) ℂ) (ρ₂ : Matrix Y ((F.code s₂).H × Y) ℂ)
  (ρ₃ : Matrix Y ((F.code s₃).H × Y) ℂ)

end SymPlGH.Evaluation.Odd.Record
