module

public import SymPlGH.Paper.Section15PiecesChartSignedScalar

/-!
# Reading the Gram on a signed summand
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open scoped Matrix
set_option autoImplicit false
open SymPlGH.Algebra.SuperStar
universe u

/-- Reading on the image of a summand needs only the original operator.
The two end projections disappear against the inclusion of the image. -/
theorem chart_signed_compress {F : MatFrame.{u}} {K : CutCalc F} (ω : CutSignedCoords K)
    {X : F.Obj} {B B' : FinSuperStarAlgebra} (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    (A Q : Matrix (F.L X) (F.L X) ℂ) (hA : A ∈ K.maps X X) (hQ : Q ∈ K.maps X X)
    (hcomp : ∀ f g, f ∈ K.maps X X → g ∈ K.maps X X → g * f ∈ K.maps X X)
    (hi : Q * Q = Q)
    (J : Matrix (ω.S X) (Fin B.N × Fin B'.N) ℂ) (hj : J * Jᴴ = ω.ω X X Q) (hiso : Jᴴ * J = 1)
    (hp : parityOpS (ω.par X) * J = J * gParity B B')
    (hl : ∀ x y, (Jᴴ * ω.ω X X A * J) * gLeft B B' x y = gLeft B B' x y * (Jᴴ * ω.ω X X A * J))
    (hr : ∀ x y, (Jᴴ * ω.ω X X A * J) * gRight B B' x y = gRight B B' x y * (Jᴴ * ω.ω X X A * J)) :
    ∃ c : ℂ, Q * A * Q = c • Q := by
  have hqa := hcomp _ _ hA hQ
  have ht := hcomp _ _ hQ hqa
  have hsup : Q * (Q * A * Q) * Q = Q * A * Q := by
    rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hi, Matrix.mul_assoc _ Q Q, hi]
  have hw : Jᴴ * ω.ω X X (Q * A * Q) * J = Jᴴ * ω.ω X X A * J := by
    rw [ω.comp _ _ hQ hqa, ω.comp _ _ hA hQ, ← hj]
    rw [← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, hiso, Matrix.one_mul,
      Matrix.mul_assoc _ (J * Jᴴ) J, Matrix.mul_assoc J Jᴴ J, hiso, Matrix.mul_one]
  refine chartSigned_scalar ω hB hB' _ Q ht hQ (hcomp _ _ ht hQ) hsup J hj hp ?_ ?_
  · rw [hw]
    exact hl
  · rw [hw]
    exact hr
end SymPlGH.Paper.Section15Steps

