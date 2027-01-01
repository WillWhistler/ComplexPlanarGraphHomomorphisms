module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.NormalizedKrausChannel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The anchored reader of an actual filled state

Apply a block of the old physical passage to the same filled
state, then read one occupied output coordinate. The two COPY
resolutions give both channel covariances.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix ComplexOrder

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

/-- One numbered Kraus read of the filled physical passage. -/
def filledReaderKraus (pass : Matrix (Y × I) (I × Y) ℂ) (state : Y → ℂ) (u : Y) :
    Matrix I I ℂ :=
  fun z x => (passageBlock pass z x *ᵥ state) u

variable [DecidableEq Y]
variable {pass : Matrix (Y × I) (I × Y) ℂ} (blocks : CheckerboardBlockProjections pass)
  (state : Y → ℂ)

include blocks in
/-- The uniform vector is an eigenvector of every state slice
in both orientations, with its exact original state coefficient. -/
theorem filledReaderKraus_uniform (u : Y) :
    filledReaderKraus pass state u *ᵥ (1 : I → ℂ) = state u • (1 : I → ℂ) ∧
    (filledReaderKraus pass state u)ᴴ *ᵥ (1 : I → ℂ) = star (state u) • (1 : I → ℂ) := by
  constructor
  · funext z
    have row : (∑ x, passageBlock pass z x *ᵥ state) = state := by
      rw [← Matrix.sum_mulVec,blocks.rowSum,Matrix.one_mulVec]
    have read := congrFun row u
    rw [Finset.sum_apply] at read
    simpa only [Matrix.mulVec, dotProduct, filledReaderKraus, Pi.one_apply, mul_one,
      Pi.smul_apply, smul_eq_mul] using read
  · funext x
    have col : (∑ z, passageBlock pass z x *ᵥ state) = state := by
      rw [← Matrix.sum_mulVec,blocks.columnSum,Matrix.one_mulVec]
    have read := congrFun col u
    rw [Finset.sum_apply] at read
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,filledReaderKraus,
      Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul,← star_sum]
    exact congrArg star read

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
private theorem read_inner (F G : Matrix Y Y ℂ) (herm : F.IsHermitian) (state : Y → ℂ) :
    star (F *ᵥ state) ⬝ᵥ (G *ᵥ state) = star state ⬝ᵥ (F * G) *ᵥ state := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,herm.eq]

omit [DecidableEq I] [DecidableEq Y] in
private theorem sum_read_inner (F : I → Matrix Y Y ℂ) (state : Y → ℂ) :
    (∑ a, star state ⬝ᵥ F a *ᵥ state) = star state ⬝ᵥ (∑ a,F a) *ᵥ state := by
  rw [Matrix.sum_mulVec]
  simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

include blocks in
/-- The row and column resolutions give the exact identity
covariances at the squared norm of the original filled state. -/
theorem filledReaderKraus_covariance :
    let L := filledReaderKraus pass state
    let mass := star state ⬝ᵥ state
    (∑ u, (L u)ᴴ * L u) = mass • (1 : Matrix I I ℂ) ∧
    (∑ u, L u * (L u)ᴴ) = mass • (1 : Matrix I I ℂ) := by
  intro L mass
  constructor
  · ext x w
    calc
      _ = ∑ z : I, star (passageBlock pass z x *ᵥ state) ⬝ᵥ
          (passageBlock pass z w *ᵥ state) := by
        simp only [L,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,filledReaderKraus,
          dotProduct,Pi.star_apply]
        exact Finset.sum_comm
      _ = _ := by
        simp only [read_inner _ _ (blocks.hermitian _ _),blocks.rowProduct,Matrix.smul_apply,
          smul_eq_mul,Matrix.one_apply]
        by_cases same : x = w
        · subst w
          simp only [ite_true,mul_one]
          rw [sum_read_inner,blocks.columnSum,Matrix.one_mulVec]
        · simp only [same,ite_false,Matrix.zero_mulVec,dotProduct_zero,Finset.sum_const_zero,mul_zero]
  · ext z w
    calc
      _ = ∑ x : I, star (passageBlock pass w x *ᵥ state) ⬝ᵥ
          (passageBlock pass z x *ᵥ state) := by
        simp only [L,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,filledReaderKraus,
          dotProduct,Pi.star_apply,mul_comm]
        exact Finset.sum_comm
      _ = _ := by
        simp only [read_inner _ _ (blocks.hermitian _ _),blocks.columnProduct,Matrix.smul_apply,
          smul_eq_mul,Matrix.one_apply]
        by_cases same : z = w
        · subst w
          simp only [ite_true,mul_one]
          rw [sum_read_inner,blocks.rowSum,Matrix.one_mulVec]
        · simp only [same,Ne.symm same,ite_false,Matrix.zero_mulVec,dotProduct_zero,
            Finset.sum_const_zero,mul_zero]

include blocks in
/-- The diagonal overlap is a squared norm. Its vanishing
detects the vanishing of the entire original filled block. -/
theorem filledReader_overlap (z x : I) :
    let a := passageBlock pass z x *ᵥ state
    0 ≤ star state ⬝ᵥ a ∧ (star state ⬝ᵥ a = 0 ↔ a = 0) := by
  intro a
  have norm : star a ⬝ᵥ a = star state ⬝ᵥ a := by
    change star (passageBlock pass z x *ᵥ state) ⬝ᵥ (passageBlock pass z x *ᵥ state) = _
    rw [read_inner _ _ (blocks.hermitian _ _),(blocks.idempotent z x).eq]
  rw [← norm]
  exact ⟨dotProduct_star_self_nonneg a,dotProduct_star_self_eq_zero (v := a)⟩

end SymPlGH.CopyPartition
