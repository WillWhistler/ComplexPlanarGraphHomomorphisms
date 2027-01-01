module

public import SymPlGH.Core.Code.CodeProjectionCableNaturality
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# Naturality of the restricted code exchange

The original crossing is natural for the code's passage through the
physical pair. Applying the two adjacent placements and restricting
the physical pair reproduces the code crossing and its naturality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- The original carrier crossing slides through the cabled code.
The same slide for the compressed exchange uses the physical
inclusion in each pair of cable positions. -/
theorem projectionCodeExchange_natural
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × A) (A × V) ℂ)
    (J : Matrix (V × V) A ℂ) (iso : Jᴴ * J = 1)
    (Ciso : Cᴴ * C = 1) (Ccoiso : C * Cᴴ = 1)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J)
    (support : successiveCarrierPassage C C * ((1 : Matrix A A ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix A A ℂ)) * successiveCarrierPassage C C)
    (carrierSlide : successiveCarrierPassage C C * ((1 : Matrix A A ℂ) ⊗ₖ R) =
      (R ⊗ₖ (1 : Matrix A A ℂ)) * successiveCarrierPassage C C)
    (selfAdjoint : (restrictProbePassage J (successiveCarrierPassage C C))ᴴ =
      restrictProbePassage J (successiveCarrierPassage C C)) :
    let E := restrictProbePassage J (successiveCarrierPassage C C)
    MatrixPassNatural (successiveCablePassage E E) (successiveCablePassage E E) E := by
  let H := successiveCarrierPassage C C
  let E := restrictProbePassage J H
  let Q := Cᴴ
  let P := Eᴴ
  let D := successiveCablePassage R R
  have Hunit := successiveCarrierPassage_unitary C C Ciso Ccoiso Ciso Ccoiso
  have Eunit := restrictProbePassage_unitary_of_projection H J iso Hunit.1 support
  have Hread : Hᴴ = successiveCablePassage Q Q := successiveCarrierPassage_adjoint C C
  have Qiso : Qᴴ * Q = 1 := by simpa only [Q, Matrix.conjTranspose_conjTranspose] using Ccoiso
  have Qcoiso : Q * Qᴴ = 1 := by simpa only [Q, Matrix.conjTranspose_conjTranspose] using Ciso
  have Piso : Pᴴ * P = 1 := by simpa only [P, Matrix.conjTranspose_conjTranspose] using Eunit.2
  have Pcoiso : P * Pᴴ = 1 := by simpa only [P, Matrix.conjTranspose_conjTranspose] using Eunit.1
  have HbackIso : Hᴴᴴ * Hᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using Hunit.2
  have Jread : H * ((1 : Matrix A A ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix A A ℂ)) * E :=
    restrictProbePassage_slide J H (restrictProbePassage_block_slide_of_projection H J iso support)
  have incl : MatrixPassNatural P Hᴴ J :=
    matrixCarrierNaturality_inverse E H J Jread Eunit.2 Hunit.1
  have inclAdj : MatrixPassNatural Hᴴ P Jᴴ := incl.adjoint Pcoiso HbackIso
  have natR : MatrixPassNatural (successiveCablePassage Q Q) (successiveCablePassage Q Q) R := by
    simpa only [Hread] using matrixCarrierNaturality_inverse H H R carrierSlide Hunit.2 Hunit.1
  have natD : MatrixPassNatural (successiveCablePassage Hᴴ Q) (successiveCablePassage Q Hᴴ) D := by
    simpa only [Hread] using natR.successive_cable_coupon natR
  have natC : MatrixPassNatural (successiveCablePassage P Q) (successiveCablePassage Q P) C := by
    have read := ((MatrixPassNatural.one Q).kronecker inclAdj).mul
      (natD.mul (incl.kronecker (MatrixPassNatural.one Q)))
    have compressed : ((1 : Matrix V V ℂ) ⊗ₖ Jᴴ) * (D * (J ⊗ₖ (1 : Matrix V V ℂ))) = C :=
      inclusion.compress_eq iso
    rwa [compressed] at read
  have natQ : MatrixPassNatural (successiveCablePassage Q P) (successiveCablePassage P Q) Q :=
    natC.adjoint (successiveCablePassage_unitary P Q Piso Pcoiso Qiso Qcoiso).2
      (successiveCablePassage_unitary Q P Qiso Qcoiso Piso Pcoiso).1
  have natH : MatrixPassNatural (successiveCablePassage Hᴴ P) (successiveCablePassage P Hᴴ) Hᴴ := by
    simpa only [Hread] using natQ.successive_cable_coupon natQ
  have final := ((MatrixPassNatural.one P).kronecker inclAdj).mul
    (natH.mul (incl.kronecker (MatrixPassNatural.one P)))
  rw [incl.compress_eq iso] at final
  have equal : P = E := selfAdjoint
  simpa only [equal] using final

end SymPlGH.CopyPartition
