module

public import SymPlGH.Problem.Ordinary.OrdinaryCodeHalfPassageUnitary
public import SymPlGH.Literature.CodeDiagramNativeInvolution
public import SymPlGH.Core.Physical.PhysicalDoubleCodePassage

/-!
# Symmetry of the paired code crossing

The two physical directions agree with inverse passages on the
selected range. Cabling the two inclusion slides preserves both
copy ranges and makes the supported paired crossing self-adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Kronecker Classical

variable {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]

local notation "Pair" => C × C
local notation "I₁" => (1 : Matrix C C ℂ)
local notation "I₂" => (1 : Matrix Pair Pair ℂ)
local notation "Iᵃ" => (1 : Matrix A A ℂ)

/-- The directed code word preserves the opposite pair support,
and its compression is self-adjoint on the two code labels. -/
theorem ordinaryPairedCode_support_and_selfAdjoint
    (R : Matrix Pair Pair ℂ) (J : Matrix Pair A ℂ) (iso : Jᴴ*J = 1)
    (rIso : Rᴴ*R = 1) (rCoiso : R*Rᴴ = 1)
    (C₀ : Matrix (C × A) (A × C) ℂ) (cIso : C₀ᴴ*C₀ = 1) (cCoiso : C₀*C₀ᴴ = 1)
    (forward : MatrixPassNatural C₀ (successiveCablePassage R R) J)
    (backward : successiveCarrierPassage R R * (I₁ ⊗ₖ J) = (J ⊗ₖ I₁) * C₀ᴴ) :
    let D := successiveCarrierPassage C₀ C₀
    let Q := J*Jᴴ
    let E := restrictProbePassage J D
    D * (Iᵃ ⊗ₖ Q) = (Q ⊗ₖ Iᵃ) * D ∧ Eᴴ = E := by
  intro D Q E
  let U := successiveCablePassage R R
  let V := successiveCarrierPassage R R
  let W := successiveCarrierPassage U U
  let L := J ⊗ₖ I₂
  let P := I₂ ⊗ₖ J
  have h := successiveCablePassage_unitary R R rIso rCoiso rIso rCoiso
  have wUnit := successiveCarrierPassage_unitary U U h.1 h.2 h.1 h.2
  have dUnit := successiveCarrierPassage_unitary C₀ C₀ cIso cCoiso cIso cCoiso
  have natural : W * L = P * D := forward.successiveCarrier forward
  have mirrored : W * P = L * Dᴴ := by
    change successiveCarrierPassage (successiveCablePassage R R) (successiveCablePassage R R) * P =
      L * (successiveCarrierPassage C₀ C₀)ᴴ
    rw [successiveCarrierPassage_successiveCablePassage, successiveCarrierPassage_adjoint]
    exact successiveCablePassage_carrierNaturality C₀ᴴ C₀ᴴ V V J backward backward
  have pIso : Pᴴ*P = 1 := by
    simp only [P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have pRange : P*Pᴴ = I₂ ⊗ₖ Q := by
    simp only [P, Q, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have lRange : L*Lᴴ = Q ⊗ₖ I₂ := by
    simp only [L, Q, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have moved : W * (I₂ ⊗ₖ Q) = (Q ⊗ₖ I₂) * W := by
    rw [← pRange, ← lRange]
    have equal := congrArg (fun N => N * Nᴴ) mirrored
    have relay : W * (P * Pᴴ) * Wᴴ = L * Lᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at equal
      have rhs : (L*Dᴴ) * (D*Lᴴ) = L*Lᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, dUnit.1, Matrix.one_mul]
      rw [rhs] at equal
      simpa only [Matrix.mul_assoc] using equal
    rw [← relay, Matrix.mul_assoc (W * (P*Pᴴ)), wUnit.1, Matrix.mul_one]
  have inRead : L * (Iᵃ ⊗ₖ Q) = (I₂ ⊗ₖ Q) * L := by
    simp only [L, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have outRead : (Q ⊗ₖ I₂) * P = P * (Q ⊗ₖ Iᵃ) := by
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have supported : D * (Iᵃ ⊗ₖ Q) = (Q ⊗ₖ Iᵃ) * D := by
    have same : P * (D*(Iᵃ ⊗ₖ Q)) = P * ((Q ⊗ₖ Iᵃ)*D) := by
      calc
        _ = W * (L * (Iᵃ ⊗ₖ Q)) := by rw [← Matrix.mul_assoc, ← natural, Matrix.mul_assoc]
        _ = (Q ⊗ₖ I₂) * (W * L) := by
          rw [inRead, ← Matrix.mul_assoc, moved, Matrix.mul_assoc]
        _ = _ := by rw [natural, ← Matrix.mul_assoc, outRead, Matrix.mul_assoc]
    have remove := congrArg (Pᴴ * ·) same
    simpa only [← Matrix.mul_assoc Pᴴ P, pIso, Matrix.one_mul] using remove
  refine ⟨supported, ?_⟩
  have double : W * (W * L) = L := by
    rw [natural, ← Matrix.mul_assoc, mirrored, Matrix.mul_assoc, dUnit.1, Matrix.mul_one]
  have mate : Wᴴ * L = W * L := by
    calc
      _ = Wᴴ * (W * (W * L)) := by rw [double]
      _ = _ := by rw [← Matrix.mul_assoc Wᴴ W, wUnit.1, Matrix.one_mul]
  let J₂ := J ⊗ₖ J
  have chart : J₂ = L * (Iᵃ ⊗ₖ J) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have compression : J₂ᴴ * W * J₂ = E := pairedPassage_compress R C₀ J iso forward
  have read : Wᴴ * J₂ = W * J₂ := by
    first | rw [chart, ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc W, mate] | (rw [chart]; dsimp only; rw [← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc W, mate])
  rw [← compression, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using congrArg (J₂ᴴ * ·) read

end SymPlGH
