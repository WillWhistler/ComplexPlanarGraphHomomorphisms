module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

/-!
# Passing is inherited by natural isometric sub-carriers (Lemmas 15.16 and 13.19)

Lemma 15.16 and Lemma 13.19 (the
right action `openedRight c T = cᴴ (1 ⊗ R_(T η)) c` of the reference on the opening of a carrier).

For an isometry `M` from a carrier `Y` into a carrier `Y'` intertwining the passages together with its
adjoint, the right action of the reference on the opening of `Y` is the compression by `M` of the right
action on the opening of `Y'`; so a central element whose right action on the opening of `Y'` is its left
action has the same property on `Y` (`passesCarrier_of_isometry`). For carriers of a code family and a
natural isometry of carriers this holds for the compressed passages of every slot resolution
(`passesCarrier_of_hom`). With `passesCarrier_tensor`, a component passing the carriers of a
word passes every carrier carried by a natural isometry into that word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

section Generic

variable {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)

/-- **Passing is inherited by a natural isometric sub-carrier**: if an isometry `M : Y → Y'` intertwines
the passages, with its adjoint, then a central element passing `Y'` passes `Y`: the right action on the
opening of `Y` is the compression of that on the opening of `Y'`. -/
theorem passesCarrier_of_isometry {c : Matrix (Y × X) (X × Y) ℂ} {c' : Matrix (Y' × X) (X × Y') ℂ}
    (M : Matrix Y' Y ℂ) (iso : Mᴴ * M = 1)
    (nat : c' * ((1 : Matrix X X ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix X X ℂ)) * c)
    (natAdj : c * ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) = (Mᴴ ⊗ₖ (1 : Matrix X X ℂ)) * c')
    {z : Matrix X X ℂ} (h : PassesCarrier m η c' z) : PassesCarrier m η c z := by
  unfold PassesCarrier openedRight at h ⊢
  set F := frobRight m (z * η)
  have hc : c = (Mᴴ ⊗ₖ (1 : Matrix X X ℂ)) * c' * ((1 : Matrix X X ℂ) ⊗ₖ M) := by
    rw [← natAdj, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one,
      Matrix.mul_one]
  have hcH : cᴴ = ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) * c'ᴴ * (M ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [hc]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have mid : (M ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ F) * c =
      ((1 : Matrix Y' Y' ℂ) ⊗ₖ F) * (c' * ((1 : Matrix X X ℂ) ⊗ₖ M)) := by
    rw [nat, ← Matrix.mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  calc cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ F) * c
      = ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) * c'ᴴ * ((M ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ F) * c) := by
        rw [hcH]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) * (c'ᴴ * ((1 : Matrix Y' Y' ℂ) ⊗ₖ F) * c') *
          ((1 : Matrix X X ℂ) ⊗ₖ M) := by
        rw [mid]
        simp only [Matrix.mul_assoc]
    _ = z ⊗ₖ (1 : Matrix Y Y ℂ) := by
        rw [h, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_one, iso]

end Generic

section Carriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : Frames.CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}

/-- **A natural isometric sub-carrier is passed by every projection passing the ambient carrier**
(Lemma 15.16: the ranges of actual projections on such words that the passages keep). -/
theorem passesCarrier_of_hom {M : Matrix Z Y ℂ} (hM : Frames.CodeFamily.Carrier.Hom P Q M) (iso : Mᴴ * M = 1)
    {z : Matrix (Fin k) (Fin k) ℂ}
    (h : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) z) :
    PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) z :=
  passesCarrier_of_isometry _ _ M iso
    ((matrixCarrierNaturality_iff_block _ _ M).mpr fun a b => Frames.CodeFamily.Carrier.Hom.compPass R hM a b)
    ((matrixCarrierNaturality_iff_block _ _ Mᴴ).mpr fun a b =>
      Frames.CodeFamily.Carrier.Hom.compPass R hM.adjoint a b) h

end Carriers

end SymPlGH.Evaluation.Odd.Fine
