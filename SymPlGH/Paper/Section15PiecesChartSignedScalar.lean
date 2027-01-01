module

public import SymPlGH.Paper.Section15PiecesSignedGram
public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# Scalar operators on a cut in signed coordinates

Evenness passes to the graded product through a parity-preserving matrix.
The two multiplication actions force a scalar there. Faithfulness then
recovers that scalar on the original cut.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar
open scoped Matrix

/-- An operator supported by the cut is scalar on it if the signed
compression commutes with both multiplications of the graded product. -/
theorem chartSigned_scalar {F : MatFrame.{u}} {K : CutCalc F} (ω : CutSignedCoords K)
    {X : F.Obj} {B B' : FinSuperStarAlgebra} (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    (T Q : Matrix (F.L X) (F.L X) ℂ) (hT : T ∈ K.maps X X) (hQ : Q ∈ K.maps X X)
    (hqt : Q * T ∈ K.maps X X) (ht : Q * T * Q = T)
    (J : Matrix (ω.S X) (Fin B.N × Fin B'.N) ℂ) (hj : J * Jᴴ = ω.ω X X Q)
    (hp : parityOpS (ω.par X) * J = J * gParity B B')
    (hl : ∀ x y, (Jᴴ * ω.ω X X T * J) * gLeft B B' x y = gLeft B B' x y * (Jᴴ * ω.ω X X T * J))
    (hr : ∀ x y, (Jᴴ * ω.ω X X T * J) * gRight B B' x y = gRight B B' x y * (Jᴴ * ω.ω X X T * J)) :
    ∃ c : ℂ, T = c • Q := by
  have hs : (parityOpS (ω.par X))ᴴ = parityOpS (ω.par X) := by
    simp [parityOpS, Matrix.diagonal_conjTranspose, Pi.star_def]
  have hg : (gParity B B')ᴴ = gParity B B' := by
    rw [gParity, Matrix.conjTranspose_kronecker, B.γ_herm, B'.γ_herm]
  have hp' := congrArg Matrix.conjTranspose hp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hs, hg] at hp'
  have heven : (Jᴴ * ω.ω X X T * J) * gParity B B' =
      gParity B B' * (Jᴴ * ω.ω X X T * J) := by
    rw [Matrix.mul_assoc, ← hp, ← Matrix.mul_assoc, Matrix.mul_assoc Jᴴ,
      ω.even _ hT, ← Matrix.mul_assoc Jᴴ, hp']
    simp only [Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := gradedTensor_op_scalar hB hB' _ hl hr heven
  have hcut := congrArg (ω.ω X X) ht
  rw [ω.comp _ _ hQ hqt, ω.comp _ _ hT hQ] at hcut
  have he : ω.ω X X T = c • ω.ω X X Q := by
    calc ω.ω X X T = (J * Jᴴ) * ω.ω X X T * (J * Jᴴ) := by rw [hj, hcut]
      _ = J * (Jᴴ * ω.ω X X T * J) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = c • ω.ω X X Q := by rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hj]
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply ω.faithful _ ((K.maps X X).sub_mem hT ((K.maps X X).smul_mem c hQ))
  rw [map_sub, map_smul, he, sub_self]

end SymPlGH.Paper.Section15Steps
