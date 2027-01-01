module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTracesOn

/-!
# The traces of a product of three opened readers at slots from joint traces with weights (Lemma 15.17)

See Section 15.

When the comparison code acts only at a corner and its points sit at the heads of the old codes, the joint slices
`ρ₃(h) ρ₂(p') ρ₁(p)` have traces `d conj W(p, p', h)` for joint weights `W` (at the cell
`W(p, p', h) = η₁(p) η₂(p') (Q_(p,p') P₀ η)_h`, `Q_(p,p')` the corner points at the head `(p, p')`). The trace of the
product of the three opened readers against `M ⊗ 1` is then `d tr(M E_W)`, with
`E_W = Σ W(p, p', h) R(p) R(p') R(h)` the support of the piece in the frame
(`trace_kron_mul_openedReaders₃_jw`); likewise on the right through the passage, with the left multiplications
(`trace_carried_openedReaders₃_jw`). Every slot of the regular frame carries every point of the code, so `E_W` is a
part of the identity, not `0` or `1` in general.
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

variable {s₁ s₂ s₃ : σ} (ρ₁ : Matrix Y ((F.code s₁).H × Y) ℂ) (ρ₂ : Matrix Y ((F.code s₂).H × Y) ℂ)
  (ρ₃ : Matrix Y ((F.code s₃).H × Y) ℂ)

/-- **The support in the frame of a product of opened readers with joint weights**:
`E_W = Σ W(p, p', h) R(p) R(p') R(h)` at the slots `i₁ i₂ i₃`. -/
def openedSuppW₃ (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃))) :
    Matrix (Fin k) (Fin k) ℂ :=
  ∑ p₁, ∑ p₂, ∑ p₃, W (p₁, p₂, p₃) •
    (rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ p₁) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ p₂) *
      rightMulM R.toSlotFrame.mul (R.copyImage s₃ i₃ p₃))

/-- **The carried support in the frame of a product of opened readers with joint weights**:
`Σ W(p, p', h) L(p) L(p') L(h)` at the slots `i₁ i₂ i₃`. -/
def carriedSuppW₃ (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃))) :
    Matrix (Fin k) (Fin k) ℂ :=
  ∑ p₁, ∑ p₂, ∑ p₃, W (p₁, p₂, p₃) •
    (leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ p₁) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ p₂) *
      leftMulM R.toSlotFrame.mul (R.copyImage s₃ i₃ p₃))

/-- **The left trace of a product of three opened readers at slots from joint traces with weights**
(Lemma 15.17): if `tr(ρ₃(h) ρ₂(p') ρ₁(p)) = d conj W(p, p', h)` (`d` real), then
`tr((M ⊗ 1) Θ¹ Θ² Θ³) = d tr(M E_W)`. -/
theorem trace_kron_mul_openedReaders₃_jw (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂)))
    (i₃ : Fin (Fintype.card (C.X s₃))) (M : Matrix (Fin k) (Fin k) ℂ) (d : ℂ) (hd : star d = d)
    (htr : ∀ p₁ p₂ p₃, (placeSlice ρ₃ p₃ * placeSlice ρ₂ p₂ * placeSlice ρ₁ p₁).trace =
      d * star (W (p₁, p₂, p₃))) :
    ((M ⊗ₖ (1 : Matrix Y Y ℂ)) * (actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ) *
      actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ) *
      actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ))).trace =
      d * (M * openedSuppW₃ R W i₁ i₂ i₃).trace := by
  refine trace_kron_mul_actionReader₃_of_weights R.toSlotFrame.mul M (R.copyImage s₁ i₁)
    (fun h => (placeSlice ρ₁ h)ᴴ) (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ) (R.copyImage s₃ i₃)
    (fun h => (placeSlice ρ₃ h)ᴴ) d W (fun p₁ p₂ p₃ => ?_)
  rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, ← Matrix.mul_assoc,
    htr p₁ p₂ p₃, star_mul', star_star, hd]

/-- **The right trace of a product of three opened readers at slots from joint traces of the carried fibres with
weights** (Lemma 15.17): if the carried fibres of the adjoint slices have the joint traces
`d W(p, p', h)`, then `tr(c Θ¹ Θ² Θ³ c^* (1 ⊗ M)) = d tr(E^C_W M)`. -/
theorem trace_carried_openedReaders₃_jw (V : F.Carrier Y) (hρ₁ : (F.code s₁).PlaceAction ρ₁)
    (hρ₂ : (F.code s₂).PlaceAction ρ₂) (hρ₃ : (F.code s₃).PlaceAction ρ₃)
    (nat₁ : ∀ t, PassReaderNatural (V.pass t) (F.T t s₁) (placeSlice ρ₁))
    (nat₂ : ∀ t, PassReaderNatural (V.pass t) (F.T t s₂) (placeSlice ρ₂))
    (nat₃ : ∀ t, PassReaderNatural (V.pass t) (F.T t s₃) (placeSlice ρ₃))
    (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃)))
    (M : Matrix (Fin k) (Fin k) ℂ) (d : ℂ)
    (htr : ∀ p₁ p₂ p₃, (carriedFibre (V.pass s₁) (fun h => (placeSlice ρ₁ h)ᴴ) p₁ *
      carriedFibre (V.pass s₂) (fun h => (placeSlice ρ₂ h)ᴴ) p₂ *
      carriedFibre (V.pass s₃) (fun h => (placeSlice ρ₃ h)ᴴ) p₃).trace = d * W (p₁, p₂, p₃)) :
    ((R.carrierPass V * (actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ) *
      actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ) *
      actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ)) * (R.carrierPass V)ᴴ) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ M)).trace = d * (carriedSuppW₃ R W i₁ i₂ i₃ * M).trace := by
  have hu := (R.carrierPass_unitary V).1
  set c := R.carrierPass V
  set A₁ := actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ)
  set A₂ := actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ)
  set A₃ := actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ)
  have e : c * (A₁ * A₂ * A₃) * cᴴ = (c * A₁ * cᴴ) * (c * A₂ * cᴴ) * (c * A₃ * cᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc cᴴ c, hu, Matrix.one_mul, ← Matrix.mul_assoc cᴴ c, hu, Matrix.one_mul]
  rw [e, R.actionReader_copyImage_carried hρ₁ V nat₁ i₁, R.actionReader_copyImage_carried hρ₂ V nat₂ i₂,
    R.actionReader_copyImage_carried hρ₃ V nat₃ i₃]
  exact trace_carried₃_mul_kron_of_weights R.toSlotFrame.mul M (R.copyImage s₁ i₁)
    (carriedFibre (V.pass s₁) (fun h => (placeSlice ρ₁ h)ᴴ)) (R.copyImage s₂ i₂)
    (carriedFibre (V.pass s₂) (fun h => (placeSlice ρ₂ h)ᴴ)) (R.copyImage s₃ i₃)
    (carriedFibre (V.pass s₃) (fun h => (placeSlice ρ₃ h)ᴴ)) d W htr

end SymPlGH.Evaluation.Odd.Record
