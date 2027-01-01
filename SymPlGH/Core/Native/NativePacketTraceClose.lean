module

public import SymPlGH.Core.Native.NativePacketBentTrace

/-!
# Close the bent reader with the same trace

The two reader maps are composed with the ordered trace cap. On their
original vacuum coordinates the same snake recovers the original filled state.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open scoped Matrix Kronecker

variable {X Y Z U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- Apply the given cap to the two adjacent final coordinates. -/
def closePairedEndMatrix (J : Matrix (X × Y) U ℂ) (cap : Matrix Unit (Y × Z) ℂ) : Matrix X (U × Z) ℂ :=
  (((1 : Matrix X X ℂ) ⊗ₖ cap) *
    ((J ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc X Y Z).symm id)).submatrix
      (Equiv.prodUnique X Unit).symm id

/-- The contracted middle coordinate is the old final output
of the first map and the first input of the actual cap. -/
theorem closePairedEndMatrix_apply (J : Matrix (X × Y) U ℂ) (cap : Matrix Unit (Y × Z) ℂ)
    (i : X) (u : U) (z : Z) :
    closePairedEndMatrix J cap i (u,z) = ∑ k, J (i,k) u * cap () (k,z) := by
  simp only [closePairedEndMatrix, Matrix.submatrix_apply, Equiv.prodUnique_symm_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Equiv.prodAssoc_symm_apply,
    id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro j _ different
    simp [Ne.symm different]
  · simp

variable [Fintype U]

/-- Closing a paired end after filling the two named input
coordinates reads the closed second reader against the same cap. -/
theorem closePairedEndMatrix_vacua (J : Matrix (X × Y) U ℂ) (cap : Matrix Unit (Y × Z) ℂ)
    (u : U → ℂ) (z : Z → ℂ) :
    closePairedEndMatrix J cap *ᵥ (fun p => u p.1 * z p.2) =
      fun i => ∑ j, (∑ k, (J *ᵥ u) (i,k) * cap () (k,j)) * z j := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Fintype.sum_prod_type, closePairedEndMatrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Z))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Y))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- If the second reader restores the bent first state, the
actual trace cap restores the original state from the two vacua. -/
theorem closePairedEndMatrix_restore
    (J : Matrix X Z ℂ) (S : Matrix Z Z ℂ) (T : Matrix (X × Z) U ℂ)
    (unitary : S * Sᴴ = 1) (u : U → ℂ) (z : Z → ℂ)
    (filled : T *ᵥ u = (bentTraceColumn J S).col ()) :
    closePairedEndMatrix T (pairingRow Sᵀ) *ᵥ (fun p => u p.1 * z p.2) = J *ᵥ z := by
  rw [closePairedEndMatrix_vacua, filled]
  change ((Matrix.of (fun x a => bentTraceColumn J S (x,a) ())) * Sᵀ) *ᵥ z = J *ᵥ z
  exact congrArg (· *ᵥ z) (bentTraceColumn_snake J S unitary)

end SymPlGH.NativeOwner
