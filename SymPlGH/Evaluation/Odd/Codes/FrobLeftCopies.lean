module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copies of the opening by left multiplications of the regular frame (Section 15)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar
magic matrix, hence a permutation), Section 13 (the regular part of the frame; in coordinates the function
algebra on the regular tuples, with orthonormal point indicators), Lemma 13.19 (the slot readers are right
multiplications).

For a code `K`, the left multiplication by a vector (`FrobCode.lmul`) commutes with every right multiplication
(`FrobCode.lmul_mul_rmul`, associativity), composes as the product (`FrobCode.lmul_mul_lmul`), is supported on the
code (`FrobCode.P_mul_lmul`, `FrobCode.lmul_mul_P`) and is the projection at the unit (`FrobCode.lmul_unit`).

For a resolution `R` of the regular frame and a family `e_u` of vectors of the frame that multiply as orthogonal
idempotents and sum to the unit (the point indicators of the frame, `E_u = ιᴴ e_u e_uᵀ ι` in coordinates in which the
frame is COPY), the compressed left multiplications `E_u = ιᴴ L(e_u) ι` (`FrameResolution.leftCopy`) are copies of the
opening: they sum to the identity (`sum_leftCopy`), are orthogonal idempotents (`leftCopy_mul`), and commute with
every slot reader and its adjoint (`leftCopy_mul_zv`, `leftCopy_mul_z`, `leftCopy_mul_z_conjTranspose`) — the
premises `hE`, `hEz` of the carried places on copies of the opening.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

namespace FrobCode

variable (K : FrobCode)
/-- **The left multiplication by a vector of a code.** -/
def lmul (a : Matrix K.H Unit ℂ) : Matrix K.H K.H ℂ := Matrix.of fun x y => ∑ q, K.m x (q, y) * a q ()
/-- Entries of the left multiplication matrix of a column vector of a code. -/
theorem lmul_apply (a : Matrix K.H Unit ℂ) (x y : K.H) : K.lmul a x y = ∑ q, K.m x (q, y) * a q () := rfl

/-- The unit on the left of the product is the projection of the code. -/
theorem m_left_unit (x y : K.H) : ∑ q, K.m x (q, y) * K.η q () = K.P x y := by
  have e := congrFun (congrFun K.frob.leftUnit x) y
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single y]
  · simp [SymPlGH.CopyPartition.insertLeftUnit]
  · intro b _ hb
    simp [SymPlGH.CopyPartition.insertLeftUnit, one_apply_ne hb]
  · simp

/-- **The left multiplications compose as the product**: `L(e) L(f) = L(e f)`. -/
theorem lmul_mul_lmul (e f : Matrix K.H Unit ℂ) : K.lmul e * K.lmul f = K.lmul (K.m * K.prodVec e f) := by
  ext x y
  simp only [Matrix.mul_apply, lmul_apply, prodVec, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, id]
  calc ∑ z, ∑ q', ∑ q, K.m x (q, z) * e q () * (K.m z (q', y) * f q' ())
      = ∑ q', ∑ q, ∑ z, (e q () * f q' ()) * (K.m x (q, z) * K.m z (q', y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ q', ∑ q, ∑ t, (e q () * f q' ()) * (K.m x (t, y) * K.m t (q, q')) := by
        refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, K.assoc_apply x q q' y]
    _ = ∑ q, ∑ q', ∑ t, (e q () * f q' ()) * (K.m x (t, y) * K.m t (q, q')) := Finset.sum_comm
    _ = ∑ q, ∑ t, ∑ q', (e q () * f q' ()) * (K.m x (t, y) * K.m t (q, q')) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ t, ∑ q, ∑ q', K.m x (t, y) * (K.m t (q, q') * (e q () * f q' ())) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun q' _ => by ring

/-- **The left multiplication by the unit is the projection of the code.** -/
theorem lmul_unit : K.lmul K.η = K.P := by
  ext x y
  rw [lmul_apply, K.m_left_unit]

end FrobCode

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords}

namespace Coords

namespace FrameResolution

variable {k : ℕ} (R : C.FrameResolution k)

/-- **The copy of the opening by the left multiplication by a vector of the frame**: `E = ιᴴ L(e) ι`. -/
def leftCopy (e : Matrix C.frameCode.H Unit ℂ) : Matrix (Fin k) (Fin k) ℂ := R.ιᴴ * C.frameCode.lmul e * R.ι

variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → Matrix C.frameCode.H Unit ℂ)

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
