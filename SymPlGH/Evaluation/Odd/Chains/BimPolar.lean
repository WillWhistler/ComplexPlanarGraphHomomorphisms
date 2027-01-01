module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unitary part of an isomorphism of bimodules

See Section 43 (finite Hilbert bimodules over the reference, with the adjoint as the
dagger). An isomorphism `f : X ≅ Y` of bimodules has the polar decomposition `f = u |f|` with
`|f| = (f* f)^(1/2)`: the positive part is a bimodule endomorphism (it commutes with everything
commuting with `f* f`), so the unitary part `u = f |f|⁻¹` is a unitary map of bimodules
(`BimCat.polarHom`, `polarHom_iso`, `polarHom_coiso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite
open scoped MatrixOrder ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

variable {X Y : BimCat F} (e : X ≅ Y)

/-- The positive part `f* f` of an isomorphism, a bimodule endomorphism. -/
abbrev polarGram : X ⟶ X := e.hom ≫ adj e.hom

/-- The inverse of the positive part, `g g*` for the inverse `g`. -/
abbrev polarGramInv : X ⟶ X := adj e.inv ≫ e.inv

/-- The Gram map of the isomorphism times its inverse is the identity. -/
theorem polarGram_mul_inv :
    mat (polarGram e) * mat (polarGramInv e) = 1 := by
  simp only [mat_comp, mat_adj]
  have h1 : mat e.hom * mat e.inv = 1 := by rw [← mat_comp, e.inv_hom_id, mat_id]
  have h2 : mat e.inv * mat e.hom = 1 := by rw [← mat_comp, e.hom_inv_id, mat_id]
  calc (mat e.hom)ᴴ * mat e.hom * (mat e.inv * (mat e.inv)ᴴ)
      = (mat e.hom)ᴴ * (mat e.hom * mat e.inv) * (mat e.inv)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (mat e.inv * mat e.hom)ᴴ := by rw [h1, Matrix.mul_one, conjTranspose_mul]
    _ = 1 := by rw [h2, conjTranspose_one]

/-- The inverse Gram map times the Gram map is the identity. -/
theorem polarGramInv_mul :
    mat (polarGramInv e) * mat (polarGram e) = 1 :=
  mul_eq_one_comm.mp (polarGram_mul_inv e)

/-- The Gram map `e.hom† e.hom` is positive semidefinite. -/
theorem polarGram_nonneg : 0 ≤ mat (polarGram e) := by
  simp only [mat_comp, mat_adj]
  exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)

/-- The square root of the positive part. -/
abbrev polarSqrt : Matrix X.bim.ι X.bim.ι ℂ := CFC.sqrt (mat (polarGram e))

/-- The square root of the Gram map commutes with every matrix commuting with the Gram map. -/
theorem polarSqrt_comm {B : Matrix X.bim.ι X.bim.ι ℂ} (h : Commute (mat (polarGram e)) B) :
    Commute (polarSqrt e) B := by
  unfold polarSqrt
  rw [CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

/-- The positive square root squares to the Gram map. -/
theorem polarSqrt_sq : polarSqrt e * polarSqrt e = mat (polarGram e) :=
  CFC.sqrt_mul_sqrt_self _ (polarGram_nonneg e)

/-- The square root of the Gram map is self-adjoint. -/
theorem polarSqrt_adj : (polarSqrt e)ᴴ = polarSqrt e :=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq

/-- The Gram map commutes with the left actions. -/
theorem polarGram_comm_left (a : K) : Commute (mat (polarGram e)) (X.bim.left a) :=
  (polarGram e).left_comm a

/-- The Gram map commutes with the right actions. -/
theorem polarGram_comm_right (b : Kᵐᵒᵖ) : Commute (mat (polarGram e)) (X.bim.right b) :=
  (polarGram e).right_comm b

/-- The inverse of the square root, `|f|⁻¹ = |f| (f* f)⁻¹`. -/
abbrev polarSqrtInv : Matrix X.bim.ι X.bim.ι ℂ := polarSqrt e * mat (polarGramInv e)

/-- The inverse Gram map commutes with the square root. -/
theorem polarGramInv_comm_sqrt : Commute (mat (polarGramInv e)) (polarSqrt e) := by
  have hc : Commute (polarSqrt e) (mat (polarGram e)) := polarSqrt_comm e (Commute.refl _)
  -- `(f* f)⁻¹` commutes with everything commuting with `f* f`
  change mat (polarGramInv e) * polarSqrt e = polarSqrt e * mat (polarGramInv e)
  calc mat (polarGramInv e) * polarSqrt e
      = mat (polarGramInv e) * polarSqrt e * (mat (polarGram e) * mat (polarGramInv e)) := by
        rw [polarGram_mul_inv, Matrix.mul_one]
    _ = mat (polarGramInv e) * (polarSqrt e * mat (polarGram e)) * mat (polarGramInv e) := by
        simp only [Matrix.mul_assoc]
    _ = mat (polarGramInv e) * mat (polarGram e) * polarSqrt e * mat (polarGramInv e) := by
        rw [hc.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [polarGramInv_mul, Matrix.one_mul]

/-- The inverse square root is a left inverse of the square root. -/
theorem polarSqrtInv_mul_sqrt : polarSqrtInv e * polarSqrt e = 1 := by
  unfold polarSqrtInv
  rw [Matrix.mul_assoc, (polarGramInv_comm_sqrt e).eq, ← Matrix.mul_assoc, polarSqrt_sq,
    polarGram_mul_inv]

/-- The inverse square root is self-adjoint. -/
theorem polarSqrtInv_adj : (polarSqrtInv e)ᴴ = polarSqrtInv e := by
  unfold polarSqrtInv
  rw [conjTranspose_mul, polarSqrt_adj]
  have h : (mat (polarGramInv e))ᴴ = mat (polarGramInv e) := by
    simp only [mat_comp, mat_adj, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h]
  exact (polarGramInv_comm_sqrt e).eq

/-- **The unitary part of an isomorphism of bimodules**: `u = f |f|⁻¹`. -/
def polarHom : X ⟶ Y :=
  ofMat (polarSqrtInv e) (fun a => by
      unfold polarSqrtInv
      rw [Matrix.mul_assoc, (polarGramInv e).left_comm, ← Matrix.mul_assoc,
        (polarSqrt_comm e (polarGram_comm_left e a)).eq, Matrix.mul_assoc])
    (fun b => by
      unfold polarSqrtInv
      rw [Matrix.mul_assoc, (polarGramInv e).right_comm, ← Matrix.mul_assoc,
        (polarSqrt_comm e (polarGram_comm_right e b)).eq, Matrix.mul_assoc]) ≫ e.hom

/-- The matrix of the unitary part of `e` is `e.hom` times the inverse square root of its Gram map. -/
theorem mat_polarHom : mat (polarHom e) = mat e.hom * polarSqrtInv e := rfl

/-- **The unitary part is an isometry.** -/
theorem polarHom_iso : polarHom e ≫ adj (polarHom e) = 𝟙 X := by
  apply mat_injective
  rw [mat_comp, mat_adj, mat_polarHom, mat_id, conjTranspose_mul, polarSqrtInv_adj]
  have hc : Commute (polarSqrtInv e) (polarSqrt e) := by
    unfold polarSqrtInv
    exact (Commute.refl _).mul_left (polarGramInv_comm_sqrt e)
  calc polarSqrtInv e * (mat e.hom)ᴴ * (mat e.hom * polarSqrtInv e)
      = polarSqrtInv e * mat (polarGram e) * polarSqrtInv e := by
        simp only [mat_comp, mat_adj, Matrix.mul_assoc]
    _ = polarSqrtInv e * polarSqrt e * (polarSqrt e * polarSqrtInv e) := by
        rw [← polarSqrt_sq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [polarSqrtInv_mul_sqrt, ← hc.eq, polarSqrtInv_mul_sqrt, Matrix.one_mul]

/-- **The unitary part is a coisometry.** -/
theorem polarHom_coiso : adj (polarHom e) ≫ polarHom e = 𝟙 Y := by
  -- `u` has the two-sided inverse `|f| f⁻¹`, so its left inverse `u*` is its inverse
  have hinv : mat (polarHom e) * (polarSqrt e * mat e.inv) = 1 := by
    rw [mat_polarHom]
    calc mat e.hom * polarSqrtInv e * (polarSqrt e * mat e.inv)
        = mat e.hom * (polarSqrtInv e * polarSqrt e) * mat e.inv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [polarSqrtInv_mul_sqrt, Matrix.mul_one, ← mat_comp, e.inv_hom_id, mat_id]
  have hl : (mat (polarHom e))ᴴ * mat (polarHom e) = 1 := by
    have := congrArg mat (polarHom_iso e)
    rwa [mat_comp, mat_adj, mat_id] at this
  have heq : (mat (polarHom e))ᴴ = polarSqrt e * mat e.inv := by
    calc (mat (polarHom e))ᴴ = (mat (polarHom e))ᴴ * (mat (polarHom e) * (polarSqrt e * mat e.inv)) := by
          rw [hinv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  apply mat_injective
  rw [mat_comp, mat_adj, mat_id, heq, hinv]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
