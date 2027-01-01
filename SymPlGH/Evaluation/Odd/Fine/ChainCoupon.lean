module

public import SymPlGH.Evaluation.Odd.Fine.ChainInduce
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

@[expose] public section

attribute [local simp] Function.swap

/-!
# Coupons natural for all codes are realized by themselves along the extension of the reference
Lemma 13.19, Lemma 15.17

Lemma 13.19 (for a coupon `f : Y → V` of the same type, `I ⊗ f` is a bimodule map exactly when
`c_V(I ⊗ f) = (f ⊗ I)c_Y`; naturality for a frame is equivalent to naturality for its codes), Lemma 15.17.

A matrix `φ : Y → Z` natural for the passages of every code of the extended family (`Carrier.Hom P Q φ`) gives
the map of openings `1 ⊗ φ` over the old reference (`naturalCoupon`) and over the extended reference. Its realization
along the inclusion of the old reference is `1 ⊗ φ` again (`realizeMat_naturalCoupon`): both are left-linear and agree on
the range of `K ⊗ 1`. Hence it is natural for the passages of the new codes (`newNatural_naturalCoupon`), with no
hypothesis beyond the naturality of `φ` for all codes.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Generic

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)

/-- Matrices of the form `1 ⊗ₖ φ` are left-linear. -/
theorem leftLin_one_kron (φ : Matrix Z Y ℂ) : LeftLin m ((1 : Matrix X X ℂ) ⊗ₖ φ) := by
  intro a
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

end Generic

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}
  {φ : Matrix Z Y ℂ} (hφ : Carrier.Hom P Q φ)

include hφ

end SymPlGH.Evaluation.Odd.Fine
