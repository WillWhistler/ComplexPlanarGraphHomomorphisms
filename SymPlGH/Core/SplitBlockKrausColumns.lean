module

public import SymPlGH.Core.RotatedGramChannel
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Choi columns in split matrix coordinates

A block of size d with multiplicity m contributes the Kraus
matrices I_d ⊗ E_uv / √m. Their Hilbert–Schmidt Gram is diagonal
with one entry d/m per pair (u,v). The same formula with d = 1
gives the columns of the block-centre expectation.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

/-- The carrier of a split block algebra: for each block a row index and a multiplicity index. -/
abbrev SplitBlockCarrier := (Σ a, Fin (d a) × Fin (m a))
/-- The Kraus labels: for each block a pair of multiplicity indices. -/
abbrev SplitBlockKrausLabels := (Σ a, Fin (m a) × Fin (m a))

/-- An unnormalized matrix unit acting on the multiplicity index
of one represented block. -/
def splitBlockKrausUnit (p : SplitBlockKrausLabels m) :
    Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ :=
  Matrix.blockDiagonal' (Pi.single p.1
    ((1 : Matrix (Fin (d p.1)) (Fin (d p.1)) ℂ) ⊗ₖ Matrix.single p.2.1 p.2.2 (1 : ℂ)))

/-- The multiplicity trace is normalized by the positive real
root of the block's multiplicity. -/
noncomputable def splitBlockKrausMatrix (p : SplitBlockKrausLabels m) :
    Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ :=
  (Real.sqrt (m p.1 : ℝ) : ℂ)⁻¹ • splitBlockKrausUnit d m p

/-- The column vector of each matrix in the adjacent Choi cut. -/
noncomputable def splitBlockKrausFactor :
    Matrix (SplitBlockCarrier d m × SplitBlockCarrier d m) (SplitBlockKrausLabels m) ℂ :=
  Matrix.of fun p z => splitBlockKrausMatrix d m z p.2 p.1

omit [Fintype A] in
/-- The adjoint of the split block Kraus unit at `p` is the unit with the pair of labels of `p`
    swapped. -/
theorem splitBlockKrausUnit_adjoint
    (p : SplitBlockKrausLabels m) :
    (splitBlockKrausUnit d m p)ᴴ = splitBlockKrausUnit d m ⟨p.1,p.2.swap⟩ := by
  unfold splitBlockKrausUnit
  rw [Matrix.blockDiagonal'_conjTranspose]
  congr 1
  funext a
  by_cases same : a = p.1
  · subst a
    simp [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_single]
  · simp [Pi.single_eq_of_ne same]

private theorem splitBlockKrausUnit_trace_prod
    (p q : SplitBlockKrausLabels m) :
    ((splitBlockKrausUnit d m p)ᴴ * splitBlockKrausUnit d m q).trace =
      if p = q then (d p.1 : ℂ) else 0 := by
  rw [splitBlockKrausUnit_adjoint,splitBlockKrausUnit,splitBlockKrausUnit,
    ← Matrix.blockDiagonal'_mul,Matrix.trace_blockDiagonal']
  rcases p with ⟨a,i,j⟩
  rcases q with ⟨b,k,l⟩
  by_cases same : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same,Prod.swap_prod_mk,← Matrix.mul_kronecker_mul,one_mul,
        Matrix.trace_kronecker,Matrix.trace_one,Fintype.card_fin]
      by_cases middle : i = k
      · subst k
        rw [Matrix.single_mul_single_same,one_mul]
        by_cases last : j = l
        · subst l
          simp
        · simp [last,Matrix.trace_single_eq_of_ne j l (1 : ℂ) last]
      · have different : (⟨a,(i,j)⟩ : SplitBlockKrausLabels m) ≠ ⟨a,(k,l)⟩ := by
          intro h
          exact middle (congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq)
        rw [Matrix.single_mul_single_of_ne (1 : ℂ) j i k middle 1,Matrix.trace_zero,
          mul_zero,ite_eq_right different]
    · intro x _ different
      simp [Pi.single_eq_of_ne different]
    · simp
  · rw [ite_eq_right (fun h => same (congrArg Sigma.fst h))]
    apply Finset.sum_eq_zero
    intro x _
    by_cases atBlock : x = a
    · subst x
      simp [Pi.single_eq_of_ne same]
    · simp [Pi.single_eq_of_ne atBlock]

/-- Kraus matrices from distinct blocks or off-diagonal label
pairs are orthogonal. Their squared norms are d/m. -/
theorem splitBlockKrausMatrix_trace_prod
    (p q : SplitBlockKrausLabels m) :
    ((splitBlockKrausMatrix d m p)ᴴ * splitBlockKrausMatrix d m q).trace =
      if p = q then (d p.1 : ℂ) / (m p.1 : ℂ) else 0 := by
  have real : star (Real.sqrt (m p.1 : ℝ) : ℂ) = _ := Complex.conj_ofReal _
  simp only [splitBlockKrausMatrix,Matrix.conjTranspose_smul,star_inv₀,real,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,splitBlockKrausUnit_trace_prod,smul_eq_mul]
  by_cases same : p = q
  · subst q
    rw [ite_eq_left rfl,ite_eq_left rfl,← mul_assoc,← pow_two,inv_pow,
      ← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,div_eq_mul_inv,
      mul_comm]
  · simp [same]

/-- The column Gram of the rotated Choi factor exhibits the
nonzero block eigenvalues. -/
theorem splitBlockKrausFactor_rotated_columnGram :
    (adjointAdjacentFactor (splitBlockKrausFactor d m))ᴴ *
      adjointAdjacentFactor (splitBlockKrausFactor d m) =
      Matrix.diagonal fun p : SplitBlockKrausLabels m => (d p.1 : ℂ) / (m p.1 : ℂ) := by
  ext p q
  have traceRead := splitBlockKrausMatrix_trace_prod d m q p
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,adjointAdjacentFactor,
    splitBlockKrausFactor,Matrix.of_apply,starRingEnd_apply,star_star,
    Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Matrix.diagonal_apply] at traceRead ⊢
  have swap :
      (if q = p then (d q.1 : ℂ) / (m q.1 : ℂ) else 0) =
      (if p = q then (d p.1 : ℂ) / (m p.1 : ℂ) else 0) := by
    by_cases same : p = q
    · subst q
      rfl
    · simp [same,Ne.symm same]
  rw [← swap,← traceRead,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

end SymPlGH
