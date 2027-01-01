module

public import SymPlGH.Problem.Ordinary.OrdinaryAmbientReaderSlides

/-!
# Ambient crossing generators for the ordinary code

The fixed code passes the original four-cycle in the inverse
carrier convention. Both ordered mixed half-passages are natural
by the physical four-cycle equations and the same split chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Kronecker Classical

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

local notation "Pair" => V × V
local notation "Iᵃ" => (1 : Matrix A A ℂ)

/-- The physical crossing and its adjoint pass the fixed
code on the original two consecutive colour sites. -/
theorem ordinaryAmbient_crossing_natural
    (R : Matrix Pair Pair ℂ) (C : Matrix (V × A) (A × V) ℂ)
    (cIso : Cᴴ*C = 1) (cCoiso : C*Cᴴ = 1)
    (carrierSlide : successiveCarrierPassage C C * (Iᵃ ⊗ₖ R) =
      (R ⊗ₖ Iᵃ) * successiveCarrierPassage C C) :
    let B := successiveCablePassage Cᴴ Cᴴ
    MatrixPassNatural B B R ∧ MatrixPassNatural B B Rᴴ := by
  intro B
  let P := successiveCarrierPassage C C
  have pUnit := successiveCarrierPassage_unitary C C cIso cCoiso cIso cCoiso
  have read := matrixCarrierNaturality_inverse P P R carrierSlide pUnit.2 pUnit.1
  have reflected := read.adjoint (by simpa only [Matrix.conjTranspose_conjTranspose] using pUnit.1)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using pUnit.2)
  rw [successiveCarrierPassage_adjoint] at read reflected
  exact ⟨read, reflected⟩

end SymPlGH
