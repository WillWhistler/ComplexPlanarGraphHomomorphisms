module

public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The normalized atom chart of a uniform split code

The code columns are the original block projections read in matrix
entry order. The length is the square root of their common rank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)

local notation "Atom" => Fin D.blockCount

/-- The block projection columns in original matrix-entry order. -/
def atomColumnMatrix : Matrix (I × I) Atom ℂ :=
  Matrix.of fun p a => D.codeAtom a p.1 p.2

/-- The positive Hilbert–Schmidt normalization of a block of
multiplicity one. -/
def atomColumnLength (root : Atom) : ℂ := (Real.sqrt (D.size root : ℝ) : ℂ)

/-- Normalize all block projection columns by the same length. -/
def uniformAtomChart (root : Atom) : Matrix (I × I) Atom ℂ :=
  (D.atomColumnLength root)⁻¹ • D.atomColumnMatrix

/-- The column length of every atom is nonzero. -/
theorem atomColumnLength_ne_zero (root : Atom) : D.atomColumnLength root ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast D.size_pos root)).ne'

/-- Each scaled chart column is exactly its original code atom. -/
theorem uniformAtomChart_scaled (root a : Atom) :
    entries (D.codeAtom a) = D.atomColumnLength root • (D.uniformAtomChart root).col a := by
  funext p
  simp only [uniformAtomChart,Matrix.col_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
    atomColumnMatrix,Matrix.of_apply,← mul_assoc,mul_inv_cancel₀ (D.atomColumnLength_ne_zero root),
    one_mul,entries]

private theorem atomColumnMatrix_gram (root : Atom) (one : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root) :
    D.atomColumnMatrixᴴ * D.atomColumnMatrix = (D.size root : ℂ) • (1 : Matrix Atom Atom ℂ) := by
  ext a b
  have trace (i : Atom) : (D.codeAtom i).trace = (D.size root : ℂ) := by
    rw [D.codeAtom_trace,one,mul_one,uniform]
  have read : (D.atomColumnMatrixᴴ * D.atomColumnMatrix) a b = ((D.codeAtom a)ᴴ * D.codeAtom b).trace := by
    simp only [atomColumnMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
      Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [read,(D.codeAtom_hermitian a).eq,D.codeAtom_mul]
  by_cases same : a = b
  · subst b
    simp [trace]
  · simp [same]

/-- For a uniform split code with multiplicity one, the atom chart is an isometry. -/
theorem uniformAtomChart_isometry (root : Atom) (one : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root) :
    (D.uniformAtomChart root)ᴴ * D.uniformAtomChart root = 1 := by
  let α := D.atomColumnLength root
  have real : star α = α := Complex.conj_ofReal _
  have square : α * α = (D.size root : ℂ) := by
    change (Real.sqrt (D.size root : ℝ) : ℂ) * (Real.sqrt (D.size root : ℝ) : ℂ) = _
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  unfold uniformAtomChart
  rw [Matrix.conjTranspose_smul,star_inv₀,real,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    D.atomColumnMatrix_gram root one uniform,smul_smul,← mul_inv_rev,square,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (D.size_pos root).ne'),one_smul]

/-- The chart spans exactly the common commutant projection. -/
theorem uniformAtomChart_projection (root : Atom) (one : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root) :
    D.uniformAtomChart root * (D.uniformAtomChart root)ᴴ = D.commutantChannel := by
  let B := D.uniformAtomChart root
  let Q := D.commutantChannel
  let α := D.atomColumnLength root
  have col (a : Atom) : B.col a = α⁻¹ • entries (D.codeAtom a) := rfl
  have inside : Q * B = B := by
    ext p a
    change (Q *ᵥ B.col a) p = B.col a p
    rw [col,Matrix.mulVec_smul,D.commutantChannel_fixes_atom a]
  have kept : Q * (B * Bᴴ) = B * Bᴴ := by rw [← Matrix.mul_assoc,inside]
  have opposite : (B * Bᴴ) * Q = B * Bᴴ := by
    have qHerm : Qᴴ = Q := D.commutantChannel_hermitian
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,qHerm] using
      congrArg Matrix.conjTranspose kept
  have reverse : (B * Bᴴ) * Q = Q := by
    ext p q
    let X : Matrix I I ℂ := Matrix.of fun i j => Q (i,j) q
    have fixed : Q *ᵥ entries X = entries X := by
      funext i
      exact congrArg (fun M : Matrix (I × I) (I × I) ℂ => M i q) D.commutantChannel_idempotent.eq
    obtain ⟨c,hc⟩ := D.coefficients_of_code_fixed one X fixed
    have vector : entries X = B *ᵥ (fun a => α * c a) := by
      funext i
      have h := congrArg (fun M : Matrix I I ℂ => M i.1 i.2) hc
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
      change X i.1 i.2 = (B *ᵥ (fun a => α * c a)) i
      rw [h,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro a _
      change c a * D.codeAtom a i.1 i.2 = (α⁻¹ * D.codeAtom a i.1 i.2) * (α * c a)
      calc
        _ = (α⁻¹ * α) * (c a * D.codeAtom a i.1 i.2) := by
          rw [inv_mul_cancel₀ (D.atomColumnLength_ne_zero root),one_mul]
        _ = _ := by ring
    change ((B * Bᴴ) *ᵥ entries X) p = entries X p
    rw [vector,Matrix.mulVec_mulVec,Matrix.mul_assoc B Bᴴ B,
      D.uniformAtomChart_isometry root one uniform,Matrix.mul_one]
  exact opposite.symm.trans reverse

end SymPlGH.SplitExpectationModel
