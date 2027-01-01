module

public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Faithful source states from concrete Hilbert matrices

The Hilbert trace of a faithful finite dagger matrix read is a
Hermitian functional that detects every outgoing adjoint square.
It supplies the source state for the trivial-coefficient expectation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory
open scoped ComplexOrder Matrix

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} (index : C → Type w) [∀ X, Fintype (index X)]
variable (read : ∀ X Y, (X ⟶ Y) →ₗ[ℂ] Matrix (index Y) (index X) ℂ)

/-- The Hilbert trace, divided by the dimension at a live object,
supplies the faithful state needed for `expectRowState`. -/
def RowState.ofMatrixRead (X : C) (faithful : ∀ Y, Function.Injective (read X Y))
    (readComp : ∀ {Y Z W : C} (f : Y ⟶ Z) (g : Z ⟶ W), read Y W (f ≫ g) = read Z W g * read Y Z f)
    (readAdjoint : ∀ {Y Z : C} (f : Y ⟶ Z), read Z Y (d.adjoint f) = (read Y Z f)ᴴ) :
    RowState d X where
  functional := (↑(max 1 (Fintype.card (index X))) : ℂ)⁻¹ •
    (Matrix.traceLinearMap (index X) ℂ ℂ).comp (read X X)
  hermitian f := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
      readAdjoint, Matrix.trace_conjTranspose, smul_eq_mul, star_mul, star_inv₀, star_natCast]
    exact mul_comm _ _
  positive Y f := by
    change 0 ≤ ((↑(max 1 (Fintype.card (index X))) : ℂ)⁻¹ * (read X X (f ≫ d.adjoint f)).trace).re
    rw [readComp, readAdjoint]
    exact Complex.nonneg_iff.mp (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Matrix.posSemidef_conjTranspose_mul_self (read X Y f)).trace_nonneg) |>.1
  faithful Y f hf := by
    let n := max 1 (Fintype.card (index X))
    change (↑n : ℂ)⁻¹ * (read X X (f ≫ d.adjoint f)).trace = 0 at hf
    rw [readComp, readAdjoint] at hf
    have live : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
    have zero := (mul_eq_zero.mp hf).resolve_left (inv_ne_zero live)
    apply faithful Y
    rw [map_zero]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zero

end SymPlGH.ComplexDagger
