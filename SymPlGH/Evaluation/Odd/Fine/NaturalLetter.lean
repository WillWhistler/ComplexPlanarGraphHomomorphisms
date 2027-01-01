module

public import SymPlGH.Evaluation.Odd.Fine.CarrierLetter
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Frames.CarrierHomOpened

/-!
# The opened algebra of a carrier with a natural product at a component (Section 15)

Lemma 15.17, Lemma 13.19, Lemma 15.16 (`F(Z_R)`).

For a carrier `P` of a code family whose code passages have the carrier row sums, and a special
dagger Frobenius product `μ` on `P` with the unit of ones that is natural for the codes
(`Carrier.Hom (P ⊗ P) P μ`), on a slot resolution:

* `compPass_productNatural_of_hom`: the compressed passage is natural for `μ` (through
  `compPass_tensor` and `Carrier.Hom.compPass`), hence for its adjoint coproduct;
* `naturalLetterData`: the opening with the product `μ` is an opened letter at every passing
  component. With `μ` the coordinate COPY this is `carrierLetterData`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The compressed passage is natural for a natural product of the carrier**, in carrier form. -/
theorem compPass_productNatural_of_hom {μ : Matrix Y (Y × Y) ℂ}
    (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ) :
    F.compPass P sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ μ) =
      (μ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (F.compPass P sort R.ι) (F.compPass P sort R.ι) := by
  rw [← CodeFamily.compPass_tensor R P P, matrixCarrierNaturality_iff_block]
  exact fun a b => CodeFamily.Carrier.Hom.compPass R hμ a b

/-- **The adjoint of the compressed passage is natural for the coproduct `μᴴ`.** -/
theorem compPass_coproductNatural_of_hom {μ : Matrix Y (Y × Y) ℂ}
    (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ) :
    MatrixPassNatural (F.compPass P sort R.ι)ᴴ
      (successiveCablePassage (F.compPass P sort R.ι)ᴴ (F.compPass P sort R.ι)ᴴ) μᴴ := by
  have h := congrArg conjTranspose (compPass_productNatural_of_hom R P hμ)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
  unfold MatrixPassNatural
  rw [successiveCarrierPassage, conjTranspose_conjTranspose] at h
  exact h.symm

/-- The all-ones column on a product is the column tensor of the all-ones columns. -/
theorem onesCol_eq_columnTensor {G : Type} [Fintype G] [DecidableEq G] :
    onesCol (G × Y) = columnTensor (onesCol G) (onesCol Y) := by
  ext ⟨a, b⟩ u
  simp [onesCol, columnTensor]

variable {μ : Matrix Y (Y × Y) ℂ} (hS : SpecialDaggerFrobeniusMatrix μ (onesCol Y) 1)

variable {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
  (hp : V * Vᴴ ∈ R.refAlg)

end SymPlGH.Evaluation.Odd.Fine
