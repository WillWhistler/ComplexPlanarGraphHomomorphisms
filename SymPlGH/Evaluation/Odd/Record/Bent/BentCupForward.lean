module

public import SymPlGH.Evaluation.Odd.Record.PassCupAdjoint
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

/-!
# The forward comparison of the centre with the comparison code gives the dual reading (Lemma 15.17)

Lemma 15.17.

The cup of the centre moves the adjoint passage blocks to the forward ones (`cup_middle`); a forward comparison
`(Σ_b S_(b m) ⊗ M_b) U = U Σ_a f(a, m) p_a` gives the passed action read through `U` as the adjoint of the dual
reading of `f` (`hs_of_forward`, `dualRead_slices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition
open scoped Kronecker
namespace SymPlGH.Evaluation.Odd.Record.BentCup
variable (J Z : FrobCode) {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- The cup comparison of a Frobenius code, as a matrix on its carrier. -/
def ct (K : FrobCode) : Matrix K.H K.H ℂ := Matrix.of fun b a => K.cup a b

/-- The dual reading of a map between codes, through their cup comparisons. -/
def dualRead (f : Matrix J.H Z.H ℂ) : Matrix J.H Z.H ℂ :=
  ct J * f.map star * (ct Z).map star

/-- The adjoint of the slices of a place action against the dual reading. -/
theorem dualRead_slices (p : Matrix Y (J.H × Y) ℂ) (hp : J.PlaceAction p)
    (f : Matrix J.H Z.H ℂ) (l : Z.H) :
    (∑ b, dualRead J Z f b l • placeSlice p b)ᴴ =
      ∑ m, Z.cup l m • (∑ a, f a m • placeSlice p a) := by
  suffices h : (∑ b, dualRead J Z f b l • placeSlice p b) =
      (∑ m, Z.cup l m • (∑ a, f a m • placeSlice p a))ᴴ by
    rw [h, Matrix.conjTranspose_conjTranspose]
  simp only [dualRead, ct, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul,
    Finset.sum_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    hp.dagger, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [star_mul]
    congr 1
    ring

private theorem ksumL {I : Type} [Fintype I] (a : I → Matrix Y Y ℂ) (b : Matrix W W ℂ) :
    (∑ i, a i) ⊗ₖ b = ∑ i, a i ⊗ₖ b := by
  ext
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem ksumR {I : Type} [Fintype I] (a : Matrix Y Y ℂ) (b : I → Matrix W W ℂ) :
    a ⊗ₖ (∑ i, b i) = ∑ i, a ⊗ₖ b i := by
  ext
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Moving a cup through the middle of a sandwich of slices. -/
theorem cup_middle (S : Z.H → Z.H → Matrix Y Y ℂ) (M N : Z.H → Matrix W W ℂ)
    (hS : ∀ l b, ∑ h, Z.cup h b • (S h l)ᴴ = ∑ m, Z.cup l m • S b m)
    (hN : ∀ h, N h = ∑ b, Z.cup h b • M b) (l : Z.H) :
    ∑ h, (S h l)ᴴ ⊗ₖ N h = ∑ m, Z.cup l m • (∑ b, S b m ⊗ₖ M b) := by
  calc
    _ = ∑ b, (∑ h, Z.cup h b • (S h l)ᴴ) ⊗ₖ M b := by
      simp only [hN, ksumR, ksumL, Matrix.smul_kronecker, Matrix.kronecker_smul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [hS, ksumL, Matrix.smul_kronecker, Finset.smul_sum]
      exact Finset.sum_comm

/-- The slice condition from the forward comparison. -/
theorem hs_of_forward (S : Z.H → Z.H → Matrix Y Y ℂ) (M N : Z.H → Matrix W W ℂ)
    (hS : ∀ l b, ∑ h, Z.cup h b • (S h l)ᴴ = ∑ m, Z.cup l m • S b m)
    (hN : ∀ h, N h = ∑ b, Z.cup h b • M b)
    (p : Matrix (Y × W) (J.H × (Y × W)) ℂ) (hp : J.PlaceAction p)
    (U : Matrix (Y × W) (Y × W) ℂ) (f : Matrix J.H Z.H ℂ)
    (hF : ∀ m, (∑ b, S b m ⊗ₖ M b) * U = U * (∑ a, f a m • placeSlice p a)) (l : Z.H) :
    (∑ h, (S h l)ᴴ ⊗ₖ N h) * U = U * (∑ b, dualRead J Z f b l • placeSlice p b)ᴴ := by
  rw [cup_middle Z S M N hS hN l, dualRead_slices J Z p hp]
  simp only [Matrix.sum_mul, Matrix.smul_mul, hF, Matrix.mul_sum, Matrix.mul_smul]

end SymPlGH.Evaluation.Odd.Record.BentCup
