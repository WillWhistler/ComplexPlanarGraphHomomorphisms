module

public import SymPlGH.Core.PositiveComponentGaugeEigenvectors
public import SymPlGH.Core.RectangularProductEigenspaces

/-!
# Gram top eigenspaces in a weighted component chart

A positive Gram block can have different physical row norms.
Removing its nonzero diagonal gauge exposes a nonnegative
kernel with a common row sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Module.End
open scoped Classical Matrix

variable {X Y I J : Type} [Fintype X] [Fintype Y]

/-- The chart comes from a diagonal similarity to a nonnegative
kernel, with a common positive row sum and strictly positive
entries within each component. -/
structure GramComponentRowSumChart (H : Matrix X X ℂ) (I : Type) where
  component : X → I
  onto : Function.Surjective component
  gauge : X → ℂ
  gaugeLive : ∀ x, gauge x ≠ 0
  kernel : Matrix X X ℝ
  nonnegative : ∀ x y, 0 ≤ kernel x y
  support : ∀ x y, 0 < kernel x y ↔ component x = component y
  read : ∀ x y, H x y = gauge x * (kernel x y : ℂ) * (gauge y)⁻¹
  cap : ℝ
  positiveCap : 0 < cap
  rowCap : ∀ x, (∑ y, kernel x y) = cap

namespace GramComponentRowSumChart

variable {H : Matrix X X ℂ} (C : GramComponentRowSumChart H I)

/-- The Gram matrix entries are nonzero exactly within components. -/
theorem matrix_support (x y : X) : H x y ≠ 0 ↔ C.component x = C.component y := by
  constructor
  · intro live
    apply (C.support x y).mp
    refine (C.nonnegative x y).lt_of_ne (fun zero => live ?_)
    rw [C.read x y, ← zero, Complex.ofReal_zero, mul_zero, zero_mul]
  · intro same
    rw [C.read x y]
    exact mul_ne_zero (mul_ne_zero (C.gaugeLive x)
      (Complex.ofReal_ne_zero.mpr ((C.support x y).mpr same).ne')) (inv_ne_zero (C.gaugeLive y))

/-- Every eigenvalue of the Gram matrix has norm at most the cap. -/
theorem norm_eigenvalue_le (value : ℂ) (v : X → ℂ) (live : v ≠ 0)
    (eigen : H.mulVec v = value • v) : ‖value‖ ≤ C.cap :=
  norm_eigenvalue_le_similarity_rowSum H C.kernel C.gauge C.gaugeLive C.read C.cap
    C.nonnegative C.rowCap value v live eigen

/-- A vector is an eigenvector of the Gram block at the cap value exactly when its gauge-normalised
    entries are constant on each component. -/
theorem atCap_iff (v : X → ℂ) :
    H.mulVec v = (C.cap : ℂ) • v ↔
      ∀ x y, C.component x = C.component y → (C.gauge x)⁻¹ * v x = (C.gauge y)⁻¹ * v y :=
  similarityRowSumEigenvector_iff H C.kernel C.gauge C.gaugeLive C.read C.component C.cap
    C.nonnegative C.rowCap C.support v

/-- The gauge vector is an eigenvector at the cap. -/
theorem gauge_atCap : H.mulVec C.gauge = (C.cap : ℂ) • C.gauge :=
  (C.atCap_iff C.gauge).mpr (fun x y _ => by rw [inv_mul_cancel₀ (C.gaugeLive x),inv_mul_cancel₀ (C.gaugeLive y)])

/-- The Gram matrix has a nonzero eigenvector at the cap. -/
theorem exists_atCap [Nonempty X] : ∃ v : X → ℂ, v ≠ 0 ∧ H.mulVec v = (C.cap : ℂ) • v :=
  ⟨C.gauge, fun dead => C.gaugeLive _ (congrFun dead (Classical.choice inferInstance)), C.gauge_atCap⟩

/-- The positive top eigenvalue has one coefficient per component. -/
def capSpaceEquiv : eigenspace (Matrix.toLin' H) (C.cap : ℂ) ≃ₗ[ℂ] (I → ℂ) :=
  similarityComponentEigenspaceEquiv H C.kernel C.gauge C.gaugeLive C.read C.component C.onto
    C.cap C.nonnegative C.rowCap C.support

end GramComponentRowSumChart

/-- Positive top values agree for the two matrix products. -/
theorem gramSimilarityCaps_eq [Nonempty X] [Nonempty Y]
    (D : Matrix X Y ℂ) (left : GramComponentRowSumChart (D * Dᴴ) I)
    (right : GramComponentRowSumChart (Dᴴ * D) J) : left.cap = right.cap := by
  have forth := (exists_rectangularProductEigenvector_iff D Dᴴ (left.cap : ℂ)
    (Complex.ofReal_ne_zero.mpr left.positiveCap.ne')).mp left.exists_atCap
  have back := (exists_rectangularProductEigenvector_iff Dᴴ D (right.cap : ℂ)
    (Complex.ofReal_ne_zero.mpr right.positiveCap.ne')).mp right.exists_atCap
  obtain ⟨v,hv,ev⟩ := forth
  obtain ⟨u,hu,eu⟩ := back
  exact le_antisymm (by simpa only [Complex.norm_of_nonneg left.positiveCap.le] using
      right.norm_eigenvalue_le (left.cap : ℂ) v hv ev)
    (by simpa only [Complex.norm_of_nonneg right.positiveCap.le] using
      left.norm_eigenvalue_le (right.cap : ℂ) u hu eu)

/-- Both Gram matrices have the same number of support components. -/
theorem gramSimilarityComponentCount_eq [Nonempty X] [Nonempty Y] [Fintype I] [Fintype J]
    (D : Matrix X Y ℂ) (left : GramComponentRowSumChart (D * Dᴴ) I)
    (right : GramComponentRowSumChart (Dᴴ * D) J) : Fintype.card I = Fintype.card J := by
  have cap := gramSimilarityCaps_eq D left right
  let move := rectangularProductEigenspacesEquiv D Dᴴ (left.cap : ℂ)
    (Complex.ofReal_ne_zero.mpr left.positiveCap.ne')
  let adjustment : eigenspace (Matrix.toLin' (Dᴴ * D)) (left.cap : ℂ) ≃ₗ[ℂ]
      eigenspace (Matrix.toLin' (Dᴴ * D)) (right.cap : ℂ) :=
    LinearEquiv.ofEq _ _ (by rw [cap])
  let coefficients := left.capSpaceEquiv.symm.trans (move.trans (adjustment.trans right.capSpaceEquiv))
  simpa [Module.finrank_pi_fintype] using LinearEquiv.finrank_eq coefficients

end SymPlGH.Core
