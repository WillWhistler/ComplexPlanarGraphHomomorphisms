module

public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
/-!
# The closed diagrams and the simple verification component

Theorem 15.1 and Lemma 15.17 (the simple unit component `e` containing `α`).

A closed opened bimodule map acts on `R` by left multiplication by a central element
(`toReg_mem_centralMul`). The closed diagrams cut by the root `h` with `L_h` generate a commutative
adjoint-closed algebra of central multiplications (`closedAlgebra`), and the character `ζ_α` selects
its component `e` (`exists_verificationComponent`): a self-adjoint central idempotent below `h` with
`ζ_α(e) = 1`, passing the ranges of the letter algebras (Lemma 15.17; it need not pass a physical letter),
on which every closed diagram is a scalar
(`phys_closed_eq_smul`), so the actual closed maps are the scalars on `e` (`genSpan_closed_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ## Closed maps as matrices on `R` -/

/-- The value at the unit of a closed opened map, as a matrix on `R`. -/
def toReg (M : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix R.Reg R.Reg L.K :=
  M.submatrix (fun i => (i, ())) (fun i => (i, ()))

/-- Restricting a product to a fixed second index is the product of the restrictions. -/
theorem submatrix_mul_unique {Y : Type} [Fintype Y] (y₀ : Y) (hY : ∀ y, y = y₀) (M N : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    (M * N).submatrix (fun i => (i, y₀)) (fun i => (i, y₀)) =
      M.submatrix (fun i => (i, y₀)) (fun i => (i, y₀)) * N.submatrix (fun i => (i, y₀)) (fun i => (i, y₀)) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single y₀ (fun y _ hy => absurd (hY y) hy) (by simp)]

/-- Restricting `A ⊗ 1` to a fixed second index gives `A`. -/
theorem submatrix_kron_unique {Y : Type} [DecidableEq Y] (y₀ : Y) (A : Matrix R.Reg R.Reg L.K) :
    (A ⊗ₖ (1 : Matrix Y Y L.K)).submatrix (fun i => (i, y₀)) (fun i => (i, y₀)) = A := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

/-- The register reading is multiplicative. -/
theorem toReg_mul (M N : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) :
    toReg (M * N) = toReg M * toReg N :=
  submatrix_mul_unique () (fun _ => rfl) M N

/-- The register reading of the empty-word right action is the right multiplication. -/
theorem passRightAct_nil (z : R.Reg → L.K) :
    toReg (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) z) = R.rightMul z := by
  ext i j
  simp [toReg, passRightAct, wordPassage, RefPassage.trivial, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, rightMulR, rightMul, RecordDatum.regAlgebra]

include laws in
/-- A matrix commuting with all right multiplications is the left multiplication by its value on the
unit. -/
theorem eq_leftMul_of_comm_rightMul {T : Matrix R.Reg R.Reg L.K}
    (hT : ∀ w, T * R.rightMul w = R.rightMul w * T) : T = R.leftMul (T *ᵥ R.unit) := by
  have hRu : ∀ y, R.rightMul y *ᵥ R.unit = y := by
    intro y
    rw [← prod_eq_rightMul_mulVec, prod_eq_leftMul_mulVec, leftMul_unit laws, Matrix.one_mulVec]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  calc T *ᵥ y = T *ᵥ (R.rightMul y *ᵥ R.unit) := by rw [hRu]
    _ = R.rightMul y *ᵥ (T *ᵥ R.unit) := by rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec]
    _ = R.leftMul (T *ᵥ R.unit) *ᵥ y := by rw [← prod_eq_rightMul_mulVec, prod_eq_leftMul_mulVec]

/-- **A closed opened bimodule map is a central multiplication.** -/
theorem toReg_mem_centralMul (f : R.OMap [] []) (hf : R.OBimod laws f) :
    toReg (atUnit (R.regAlgebra laws) f) ∈ centralMul laws := by
  set T := toReg (atUnit (R.regAlgebra laws) f)
  have hR : ∀ w, T * R.rightMul w = R.rightMul w * T := by
    intro w
    have h := congrArg toReg (hf.2.2 w)
    rw [toReg_mul, toReg_mul, passRightAct_nil] at h
    exact h
  have hL : ∀ x, R.leftMul x * T = T * R.leftMul x := by
    intro x
    have h := congrArg toReg (hf.2.1 x)
    unfold toReg at h
    rw [submatrix_mul_unique () (fun _ => rfl), submatrix_mul_unique () (fun _ => rfl),
      submatrix_kron_unique ()] at h
    exact h
  have hT := eq_leftMul_of_comm_rightMul laws hR
  set x := T *ᵥ R.unit
  refine ⟨x, ?_, hT⟩
  have hcomm : ∀ y, R.prod x y = R.prod y x := by
    intro y
    have h := hL y
    rw [hT, leftMul_mul_leftMul laws, leftMul_mul_leftMul laws] at h
    exact (leftMul_injective laws h).symm
  unfold IsCentral
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← prod_eq_leftMul_mulVec, ← prod_eq_rightMul_mulVec,
    hcomm]

/-! ## The closed algebra and its component -/

variable {G : VGens R}
/-- The adjoint maps an algebra generated by an adjoint-closed set into itself. -/
theorem adj_mem_adjoin {s : Set (Matrix R.Reg R.Reg L.K)} (hs : ∀ M ∈ s, R.adj M ∈ Algebra.adjoin L.K s)
    {M : Matrix R.Reg R.Reg L.K} (hM : M ∈ Algebra.adjoin L.K s) : R.adj M ∈ Algebra.adjoin L.K s := by
  induction hM using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    have : R.adj (c • (1 : Matrix R.Reg R.Reg L.K)) = R.conj c • (1 : Matrix R.Reg R.Reg L.K) := by
      ext i j
      simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h h' h' <;> simp_all
    rw [this, ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    have : R.adj (x + y) = R.adj x + R.adj y := by ext i j; simp [RecordDatum.adj]
    rw [this]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [R.adj_mul]; exact Subalgebra.mul_mem _ hy hx


variable {laws}
variable (hG : G.Laws laws) (hroot : R.star R.root = R.root)
  (hrootp : PassesWords (laws := laws) G R.root)
  (hclosed : ∀ (d : VDiag G [] []) (U : List (Fin G.pieces)),
    PassesOn (toReg (atUnit (R.regAlgebra laws) (d.phys laws R.root)))
      (wordPassage (R.refPassage laws) (R.jflat G.base U)) (atUnit (R.regAlgebra laws) (projWord laws G.proj U)))
include hG

include hroot hrootp hclosed

end SymPlGH.Evaluation.Odd.Record
