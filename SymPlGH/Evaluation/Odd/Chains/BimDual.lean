module

public import SymPlGH.Decision.Spaces.Pair.BalFlat
public import SymPlGH.Core.MixedMatrixWord
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

/-!
# The genuine dual in the category of bimodules over the reference (Lemma 13.19)

See Lemmas 15.16 and 13.19 (`Wᵛ := F(Vᵛ)`, the genuine dual) and Lemma 15.16
(`d := a^(-1/2) ev_M : Mᵛ M → K`, unit `a^(1/2) coev_M`).

For a bimodule `M` over the reference with coordinates `ℂ^ι`, the conjugate bimodule `Mᵛ`
(`RefBimodule.conj`) has the same coordinates, the left action `a ↦ r_M(a)ᵀ` and the right action
`b ↦ l_M(b)ᵀ`. In Kronecker coordinates (rows and columns indexed by `ι × ι`, the first factor the
left letter):

* the evaluation `ev : Mᵛ M → K` reads `w̄ ⊗ w'` as the element `x` with `τ(x k) = ⟨w, w' k⟩`, in the
  basis `b_i` of the reference: `ev_(i, (s, t)) = r_M(b_i)_(s t)` (`dualEvFlat`);
* the coevaluation `coev : K → M Mᵛ` sends `x` to `x · ∑_s e_s ⊗ ē_s`:
  `coev_((s, t), j) = l_M(b_j)_(s t)` (`dualCoevFlat`).

Both are maps of bimodules, `ev` is balanced and `coev` lands in the balanced range. The snake
identities hold exactly, with the special normalization `∑ b_i² = 1` of the reference: on `M`,
`w ↦ ∑_i (b_i · coev) ⊗ b_i w ↦ ∑_(i, j) r(b_j) l(b_i) r(b_j) l(b_i) w = w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefBimodule

variable (M : RefBimodule K)

/-- The left action of the conjugate bimodule: `a ↦ r_M(a)ᵀ`. -/
def conjLeft : K →ₐ[ℂ] Matrix M.ι M.ι ℂ where
  toFun a := (M.right (op a))ᵀ
  map_one' := by rw [op_one, map_one, transpose_one]
  map_mul' a b := by rw [op_mul, map_mul, transpose_mul]
  map_zero' := by rw [op_zero, map_zero, transpose_zero]
  map_add' a b := by rw [MulOpposite.op_add, map_add, transpose_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, op_smul, op_one, map_smul, map_one, transpose_smul,
      transpose_one, Algebra.algebraMap_eq_smul_one]

/-- The right action of the conjugate bimodule: `b ↦ l_M(b)ᵀ`. -/
def conjRight : Kᵐᵒᵖ →ₐ[ℂ] Matrix M.ι M.ι ℂ where
  toFun b := (M.left (unop b))ᵀ
  map_one' := by rw [unop_one, map_one, transpose_one]
  map_mul' a b := by rw [unop_mul, map_mul, transpose_mul]
  map_zero' := by rw [unop_zero, map_zero, transpose_zero]
  map_add' a b := by rw [MulOpposite.unop_add, map_add, transpose_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, unop_smul, unop_one, map_smul, map_one, transpose_smul,
      transpose_one, Algebra.algebraMap_eq_smul_one]

/-- The left action on the conjugate is the transposed right action. -/
@[simp] theorem conjLeft_apply (a : K) : M.conjLeft a = (M.right (op a))ᵀ := rfl
/-- The right action on the conjugate is the transposed left action. -/
@[simp] theorem conjRight_apply (b : Kᵐᵒᵖ) : M.conjRight b = (M.left (unop b))ᵀ := rfl

/-- **The conjugate bimodule** `Mᵛ` (the genuine dual, Lemma 13.19). -/
def conj : RefBimodule K where
  ι := M.ι
  left := M.conjLeft
  right := M.conjRight
  left_star a := by
    simp only [conjLeft_apply, M.right_star, conjTranspose, transpose_map]
  right_star b := by
    simp only [conjRight_apply, unop_op, M.left_star, conjTranspose, transpose_map]
  commute a b := by
    simp only [conjLeft_apply, conjRight_apply, unop_op]
    rw [← transpose_mul, ← transpose_mul, M.commute]

end RefBimodule

section Families

variable {ι n m : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype m]

/-- A family of square matrices read as the rows of a matrix on `ι × ι`. -/
def famRows (G : n → Matrix ι ι ℂ) : Matrix n (ι × ι) ℂ := Matrix.of fun i p => G i p.1 p.2

/-- A family of square matrices read as the columns of a matrix on `ι × ι`. -/
def famCols (G : n → Matrix ι ι ℂ) : Matrix (ι × ι) n ℂ := Matrix.of fun p j => G j p.1 p.2

/-- The entry of the row matrix of a family `G` at `(i, p)` is the entry `G i p.1 p.2`. -/
@[simp] theorem famRows_apply (G : n → Matrix ι ι ℂ) (i : n) (p : ι × ι) :
    famRows G i p = G i p.1 p.2 := rfl

/-- The entry of the column matrix of a family `G` at `(p, j)` is the entry `G j p.1 p.2`. -/
@[simp] theorem famCols_apply (G : n → Matrix ι ι ℂ) (p : ι × ι) (j : n) :
    famCols G p j = G j p.1 p.2 := rfl

/-- Multiplying the row matrix of a family by a Kronecker product `A ⊗ₖ B` transforms each member
    to `Aᵀ * G i * B`. -/
theorem famRows_mul_kron (G : n → Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    famRows G * (A ⊗ₖ B) = famRows (fun i => Aᵀ * G i * B) := by
  ext i ⟨s, t⟩
  simp only [famRows_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- A Kronecker product `A ⊗ₖ B` times the column matrix of a family transforms each member to `A *
    G j * Bᵀ`. -/
theorem kron_mul_famCols (G : n → Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    (A ⊗ₖ B) * famCols G = famCols (fun j => A * G j * Bᵀ) := by
  ext ⟨s, t⟩ j
  simp only [famCols_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- A matrix times the row matrix of a family is the row matrix of the linear combinations of the
    family. -/
theorem mul_famRows (N : Matrix m n ℂ) (G : n → Matrix ι ι ℂ) :
    N * famRows G = famRows (fun i => ∑ j, N i j • G j) := by
  ext i ⟨s, t⟩
  simp [Matrix.mul_apply, Matrix.sum_apply]

/-- The column matrix of a family times a matrix is the column matrix of the linear combinations of
    the family. -/
theorem famCols_mul (G : n → Matrix ι ι ℂ) (N : Matrix n m ℂ) :
    famCols G * N = famCols (fun j => ∑ i, N i j • G i) := by
  ext ⟨s, t⟩ j
  simp [Matrix.mul_apply, Matrix.sum_apply, mul_comm]

/-- The row matrix of a sum of families is the sum of row matrices. -/
theorem famRows_sum {l : Type} [Fintype l] (G : l → n → Matrix ι ι ℂ) :
    famRows (fun i => ∑ x, G x i) = ∑ x, famRows (G x) := by
  ext i p
  simp [Matrix.sum_apply]

/-- The column matrix of a sum of families is the sum of column matrices. -/
theorem famCols_sum {l : Type} [Fintype l] (G : l → n → Matrix ι ι ℂ) :
    famCols (fun i => ∑ x, G x i) = ∑ x, famCols (G x) := by
  ext p i
  simp [Matrix.sum_apply]

/-- The right action map in coordinates: `(x, (p, j)) ↦ Y_j(x, p)`. -/
def actRF (Y : n → Matrix ι ι ℂ) : Matrix ι (ι × n) ℂ := Matrix.of fun x p => Y p.2 x p.1
/-- The adjoint left action map in coordinates: `((i, p), m) ↦ X_i(p, m)`. -/
def actLHF (X : n → Matrix ι ι ℂ) : Matrix (n × ι) ι ℂ := Matrix.of fun p m => X p.1 p.2 m

variable {r : Type} [Fintype r]

/-- A triple finite sum may be reversed. -/
alias famSum_rev3 := SymPlGH.Evaluation.Odd.Fine.sum_three_rev

/-- First matrix step of the snake identity. -/
theorem snake_step1 (G : n → n → Matrix ι ι ℂ) (X : n → Matrix ι ι ℂ) :
    (∑ l, famCols (G l) ⊗ₖ X l) * actLHF X =
      Matrix.of fun (q : (ι × ι) × ι) m => ∑ l, ∑ j, G l j q.1.1 q.1.2 * (X l * X j) q.2 m := by
  ext ⟨⟨s, t⟩, u⟩ m
  rw [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, kroneckerMap_apply, famCols_apply, actLHF, Matrix.of_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [famSum_rev3]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Third matrix step of the snake identity. -/
theorem snake_step3 (G H : r → Matrix ι ι ℂ) (Y : n → Matrix ι ι ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ famRows Y) * (Matrix.of fun (q : ι × (ι × ι)) (m : ι) =>
      ∑ x, G x q.1 q.2.1 * H x q.2.2 m) =
      Matrix.of fun (q : ι × n) m => ∑ x, (G x * Y q.2 * H x) q.1 m := by
  ext ⟨s, i⟩ m
  rw [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    famRows_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [famSum_rev3]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Fourth matrix step of the snake identity. -/
theorem snake_step4 (Y : n → Matrix ι ι ℂ) (Z : n → Matrix ι ι ℂ) :
    actRF Y * (Matrix.of fun (q : ι × n) m => Z q.2 q.1 m) = ∑ i, Y i * Z i := by
  ext x m
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_comm]
  simp only [actRF, Matrix.of_apply, Matrix.mul_apply]

/-- The algebraic snake identity for two commuting families whose squares sum to one. -/
theorem snake_alg (X Y : n → Matrix ι ι ℂ) (hc : ∀ i j, X i * Y j = Y j * X i)
    (hX : ∑ i, X i * X i = 1) (hY : ∑ j, Y j * Y j = 1) :
    actRF Y * ((1 : Matrix ι ι ℂ) ⊗ₖ famRows Y) * ofEquiv (Equiv.prodAssoc ι ι ι) *
      (∑ l, famCols (fun j => X j * X l) ⊗ₖ X l) * actLHF X = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, snake_step1 (fun l j => X j * X l),
    ofEquiv_mul]
  have e2 : (Matrix.of fun (q : (ι × ι) × ι) m =>
      ∑ l, ∑ j, (X j * X l) q.1.1 q.1.2 * (X l * X j) q.2 m).submatrix
        (Equiv.prodAssoc ι ι ι).symm id = Matrix.of fun (q : ι × (ι × ι)) (m : ι) =>
      ∑ x : n × n, (X x.2 * X x.1) q.1 q.2.1 * (X x.1 * X x.2) q.2.2 m := by
    ext ⟨s, t, u⟩ m
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, Fintype.sum_prod_type]
    rfl
  rw [e2, snake_step3 (fun x : n × n => X x.2 * X x.1) (fun x => X x.1 * X x.2) Y]
  rw [show (Matrix.of fun (q : ι × n) m => ∑ x : n × n, (X x.2 * X x.1 * Y q.2 * (X x.1 * X x.2)) q.1 m)
      = Matrix.of fun (q : ι × n) m =>
        (fun i => ∑ x : n × n, X x.2 * X x.1 * Y i * (X x.1 * X x.2)) q.2 q.1 m by
    ext ⟨s, i⟩ m; simp [Matrix.sum_apply]]
  rw [snake_step4 Y (fun i => ∑ x : n × n, X x.2 * X x.1 * Y i * (X x.1 * X x.2))]
  have e : ∀ i (x : n × n), Y i * (X x.2 * X x.1 * Y i * (X x.1 * X x.2)) =
      (Y i * Y i) * (X x.2 * (X x.1 * X x.1) * X x.2) := by
    intro i x
    rw [Matrix.mul_assoc (X x.2) (X x.1) (Y i), hc x.1 i, ← Matrix.mul_assoc (X x.2) (Y i) (X x.1), hc x.2 i]
    simp only [Matrix.mul_assoc]
  have e' : ∀ i, Y i * ∑ x : n × n, X x.2 * X x.1 * Y i * (X x.1 * X x.2) =
      (Y i * Y i) * ∑ x : n × n, X x.2 * (X x.1 * X x.1) * X x.2 := fun i => by
    rw [Matrix.mul_sum, Matrix.mul_sum]; exact Finset.sum_congr rfl fun x _ => e i x
  rw [Finset.sum_congr rfl fun i _ => e' i]
  rw [← Matrix.sum_mul, hY, Matrix.one_mul, Fintype.sum_prod_type, Finset.sum_comm]
  have h3 : ∀ y, ∑ x : n, X y * (X x * X x) * X y = X y * X y := fun y => by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hX, Matrix.mul_one]
  dsimp only
  simp only [h3]
  exact hX

/-- The algebraic snake identity, bracketed differently. -/
theorem snake_alg' (X Y : n → Matrix ι ι ℂ) (hc : ∀ i j, X i * Y j = Y j * X i)
    (hX : ∑ i, X i * X i = 1) (hY : ∑ j, Y j * Y j = 1) :
    actRF Y * (((1 : Matrix ι ι ℂ) ⊗ₖ famRows Y) * (ofEquiv (Equiv.prodAssoc ι ι ι) *
      (∑ l, famCols (fun j => X j * X l) ⊗ₖ X l))) * actLHF X = 1 := by
  have h := snake_alg X Y hc hX hY
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- The left action on the dual wire in coordinates: `(x, (i, u)) ↦ Y_i(u, x)`. -/
def actLDF (Y : n → Matrix ι ι ℂ) : Matrix ι (n × ι) ℂ := Matrix.of fun x p => Y p.1 p.2 x

/-- The adjoint right action on the dual wire in coordinates: `((p, j), m) ↦ X_j(m, p)`. -/
def actRDHF (X : n → Matrix ι ι ℂ) : Matrix (ι × n) ι ℂ := Matrix.of fun p m => X p.2 m p.1

/-- First matrix step of the dual snake identity. -/
theorem snakeD_step1 (A : n → Matrix ι ι ℂ) (G : n → n → Matrix ι ι ℂ) (X : n → Matrix ι ι ℂ) :
    (∑ l, (A l)ᵀ ⊗ₖ famCols (G l)) * actRDHF X =
      Matrix.of fun (q : ι × (ι × ι)) m => ∑ l, ∑ j, G l j q.2.1 q.2.2 * (X j * A l) m q.1 := by
  ext ⟨s, t, u⟩ m
  rw [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, kroneckerMap_apply, famCols_apply, actRDHF, Matrix.of_apply,
    transpose_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [famSum_rev3]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Third matrix step of the dual snake identity. -/
theorem snakeD_step3 (G H : r → Matrix ι ι ℂ) (Y : n → Matrix ι ι ℂ) :
    (famRows Y ⊗ₖ (1 : Matrix ι ι ℂ)) * (Matrix.of fun (q : (ι × ι) × ι) (m : ι) =>
      ∑ x, G x q.1.2 q.2 * H x m q.1.1) =
      Matrix.of fun (q : n × ι) m => ∑ x, (H x * Y q.1 * G x) m q.2 := by
  ext ⟨i, u⟩ m
  rw [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, famRows_apply,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [famSum_rev3]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Fourth matrix step of the dual snake identity. -/
theorem snakeD_step4 (Y : n → Matrix ι ι ℂ) (Z : n → Matrix ι ι ℂ) :
    actLDF Y * (Matrix.of fun (q : n × ι) m => Z q.1 m q.2) = (∑ i, Z i * Y i)ᵀ := by
  ext x m
  rw [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, Matrix.sum_apply]
  simp only [actLDF, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The algebraic dual snake identity. -/
theorem snakeD_alg (X Y : n → Matrix ι ι ℂ) (hc : ∀ i j, X i * Y j = Y j * X i)
    (hX : ∑ i, X i * X i = 1) (hY : ∑ j, Y j * Y j = 1) :
    actLDF Y * ((famRows Y ⊗ₖ (1 : Matrix ι ι ℂ)) * (ofEquiv (Equiv.prodAssoc ι ι ι).symm *
      (∑ l, (X l)ᵀ ⊗ₖ famCols (fun j => X l * X j)))) * actRDHF X = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    snakeD_step1 X (fun l j => X l * X j), ofEquiv_mul]
  have e2 : (Matrix.of fun (q : ι × (ι × ι)) m =>
      ∑ l, ∑ j, (X l * X j) q.2.1 q.2.2 * (X j * X l) m q.1).submatrix
        (Equiv.prodAssoc ι ι ι).symm.symm id = Matrix.of fun (q : (ι × ι) × ι) (m : ι) =>
      ∑ x : n × n, (X x.1 * X x.2) q.1.2 q.2 * (X x.2 * X x.1) m q.1.1 := by
    ext ⟨⟨s, t⟩, u⟩ m
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, Fintype.sum_prod_type]
    rfl
  rw [e2, snakeD_step3 (fun x : n × n => X x.1 * X x.2) (fun x => X x.2 * X x.1) Y]
  rw [show (Matrix.of fun (q : n × ι) m => ∑ x : n × n, (X x.2 * X x.1 * Y q.1 * (X x.1 * X x.2)) m q.2)
      = Matrix.of fun (q : n × ι) m =>
        (fun i => ∑ x : n × n, X x.2 * X x.1 * Y i * (X x.1 * X x.2)) q.1 m q.2 by
    ext ⟨i, u⟩ m; simp [Matrix.sum_apply]]
  rw [snakeD_step4 Y (fun i => ∑ x : n × n, X x.2 * X x.1 * Y i * (X x.1 * X x.2))]
  have e : ∀ i (x : n × n), X x.2 * X x.1 * Y i * (X x.1 * X x.2) * Y i =
      (Y i * Y i) * (X x.2 * (X x.1 * X x.1) * X x.2) := by
    intro i x
    have cP : Commute (X x.2 * X x.1) (Y i) := Commute.mul_left (hc x.2 i) (hc x.1 i)
    have cQ : Commute (X x.1 * X x.2) (Y i) := Commute.mul_left (hc x.1 i) (hc x.2 i)
    calc X x.2 * X x.1 * Y i * (X x.1 * X x.2) * Y i
        = X x.2 * X x.1 * Y i * ((X x.1 * X x.2) * Y i) := by rw [Matrix.mul_assoc]
      _ = X x.2 * X x.1 * Y i * (Y i * (X x.1 * X x.2)) := by rw [cQ.eq]
      _ = (X x.2 * X x.1 * Y i) * Y i * (X x.1 * X x.2) := by rw [← Matrix.mul_assoc]
      _ = Y i * Y i * (X x.2 * X x.1) * (X x.1 * X x.2) := by
          rw [cP.eq, Matrix.mul_assoc (Y i) (X x.2 * X x.1) (Y i), cP.eq]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e' : ∀ i, (∑ x : n × n, X x.2 * X x.1 * Y i * (X x.1 * X x.2)) * Y i =
      (Y i * Y i) * ∑ x : n × n, X x.2 * (X x.1 * X x.1) * X x.2 := fun i => by
    rw [Matrix.sum_mul, Matrix.mul_sum]; exact Finset.sum_congr rfl fun x _ => e i x
  rw [Finset.sum_congr rfl fun i _ => e' i]
  rw [← Matrix.sum_mul, hY, Matrix.one_mul, Fintype.sum_prod_type, Finset.sum_comm]
  have h3 : ∀ y, ∑ x : n, X y * (X x * X x) * X y = X y * X y := fun y => by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hX, Matrix.mul_one]
  dsimp only
  simp only [h3, hX, transpose_one]

end Families

namespace BimCat

variable {F : RefFrobenius K}

/-- **The genuine dual** `Mᵛ` of a bimodule over the reference. -/
def dualObj (M : BimCat F) : BimCat F := ⟨M.bim.conj⟩

variable (M : BimCat F)

/-- The evaluation `ev : Mᵛ M → K` in Kronecker coordinates: `ev_(i, (s, t)) = r_M(b_i)_(s t)`. -/
def dualEvFlat : Matrix (Fin F.k) (M.bim.ι × M.bim.ι) ℂ :=
  famRows fun i => M.bim.right (op (F.b i))

/-- The coevaluation `coev : K → M Mᵛ` in Kronecker coordinates:
`coev_((s, t), j) = l_M(b_j)_(s t)`. -/
def dualCoevFlat : Matrix (M.bim.ι × M.bim.ι) (Fin F.k) ℂ :=
  famCols fun j => M.bim.left (F.b j)

/-- The squares of the left actions of the orthonormal basis of the reference sum to one. -/
theorem sum_left_sq : ∑ l, M.bim.left (F.b l) * M.bim.left (F.b l) = 1 := by
  rw [← map_one M.bim.left, ← F.sum_sq, map_sum]; simp only [map_mul]

/-- The squares of the right actions of the orthonormal basis of the reference sum to one. -/
theorem sum_right_sq : ∑ l, M.bim.right (op (F.b l)) * M.bim.right (op (F.b l)) = 1 := by
  rw [← map_one M.bim.right, ← op_one, ← F.sum_sq, Finset.op_sum, map_sum]
  simp only [op_mul, map_mul]

/-- The evaluation is balanced: `ev ∑_l (l_M(b_l)ᵀ ⊗ l_M(b_l)) = ev`. -/
theorem dualEvFlat_balanced :
    M.dualEvFlat * ∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ M.bim.left (F.b l) = M.dualEvFlat := by
  unfold dualEvFlat
  rw [Matrix.mul_sum]
  simp only [famRows_mul_kron, transpose_transpose]
  rw [← famRows_sum]
  congr 1; funext i
  calc ∑ l, M.bim.left (F.b l) * M.bim.right (op (F.b i)) * M.bim.left (F.b l)
      = ∑ l, M.bim.right (op (F.b i)) * (M.bim.left (F.b l) * M.bim.left (F.b l)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [M.bim.commute, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_sum, sum_left_sq, Matrix.mul_one]

/-- The flat dual evaluation intertwines the left actions. -/
theorem dualEvFlat_left (a : K) :
    M.dualEvFlat * ((M.bim.right (op a))ᵀ ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
      F.leftMat a * M.dualEvFlat := by
  unfold dualEvFlat
  rw [famRows_mul_kron, mul_famRows]
  congr 1; funext i
  rw [transpose_transpose, Matrix.mul_one, ← map_mul, ← op_mul, right_expand M]
  refine Finset.sum_congr rfl fun j _ => ?_
  change F.τ (F.b j * (F.b i * a)) • _ = F.τ (F.b i * (a * F.b j)) • _
  rw [F.trace_comm, mul_assoc]

/-- The flat dual evaluation intertwines the right actions. -/
theorem dualEvFlat_right (b : Kᵐᵒᵖ) :
    M.dualEvFlat * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ M.bim.right b) =
      F.rightMat b * M.dualEvFlat := by
  unfold dualEvFlat
  rw [famRows_mul_kron, mul_famRows]
  congr 1; funext i
  rw [transpose_one, Matrix.one_mul, ← map_mul, show op (F.b i) * b = op (unop b * F.b i) by
    rw [op_mul, op_unop], right_expand M]
  refine Finset.sum_congr rfl fun j _ => ?_
  change F.τ (F.b j * (unop b * F.b i)) • _ = F.τ (F.b i * (F.b j * unop b)) • _
  rw [← mul_assoc, F.trace_comm (F.b j * unop b) (F.b i)]

/-- The coevaluation lands in the balanced range: `∑_l (r_M(b_l) ⊗ r_M(b_l)ᵀ) coev = coev`. -/
theorem dualCoevFlat_balanced :
    (∑ l, M.bim.right (op (F.b l)) ⊗ₖ (M.bim.right (op (F.b l)))ᵀ) * M.dualCoevFlat =
      M.dualCoevFlat := by
  unfold dualCoevFlat
  rw [Matrix.sum_mul]
  simp only [kron_mul_famCols, transpose_transpose]
  rw [← famCols_sum]
  congr 1; funext j
  calc ∑ l, M.bim.right (op (F.b l)) * M.bim.left (F.b j) * M.bim.right (op (F.b l))
      = ∑ l, M.bim.left (F.b j) * (M.bim.right (op (F.b l)) * M.bim.right (op (F.b l))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← M.bim.commute, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_sum, sum_right_sq, Matrix.mul_one]

/-- The flat dual coevaluation intertwines the left actions. -/
theorem dualCoevFlat_left (a : K) :
    M.dualCoevFlat * F.leftMat a =
      (M.bim.left a ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * M.dualCoevFlat := by
  unfold dualCoevFlat
  rw [kron_mul_famCols, famCols_mul]
  congr 1; funext j
  rw [transpose_one, Matrix.mul_one, ← map_mul, left_expand M]
  refine Finset.sum_congr rfl fun i _ => ?_
  change F.τ (F.b i * (a * F.b j)) • _ = F.τ (F.b i * (a * F.b j)) • _
  rfl

/-- The flat dual coevaluation intertwines the right actions. -/
theorem dualCoevFlat_right (b : Kᵐᵒᵖ) :
    M.dualCoevFlat * F.rightMat b =
      ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (M.bim.left (unop b))ᵀ) * M.dualCoevFlat := by
  unfold dualCoevFlat
  rw [kron_mul_famCols, famCols_mul]
  congr 1; funext j
  rw [transpose_transpose, Matrix.one_mul, ← map_mul, left_expand M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- The two letters `M` (`true`) and `Mᵛ` (`false`). -/
def dualLetters : Bool → BimCat F
  | true => M
  | false => dualObj M

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj

/-- The word `M`. -/
abbrev wT : BalObj (dualLetters M) := ⟨.letter true⟩
/-- The word `Mᵛ`. -/
abbrev wD : BalObj (dualLetters M) := ⟨.letter false⟩

/-- The balancing projection of the word `Mᵛ ⊗ M`. -/
theorem bP_DT : bP (dualLetters M) (.tensor (.letter false) (.letter true)) =
    ∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ M.bim.left (F.b l) := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The balancing projection of the word `M ⊗ Mᵛ` is the sum of Kronecker squares of the right
    actions of the basis. -/
theorem bP_TD : bP (dualLetters M) (.tensor (.letter true) (.letter false)) =
    ∑ l, M.bim.right (op (F.b l)) ⊗ₖ (M.bim.right (op (F.b l)))ᵀ := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The flat dual evaluation is the flat matrix of a map of balanced words. -/
theorem evB_exists : ∃ f : (⟨.tensor (.letter false) (.letter true)⟩ : BalObj (dualLetters M)) ⟶
    ⟨.empty⟩, bflat f = M.dualEvFlat := by
  refine (exists_bflat_iff _).2 ⟨?_, fun a => ?_, fun b => ?_⟩
  · rw [bP_DT]
    exact (congrArg (· * _) (Matrix.one_mul M.dualEvFlat)).trans M.dualEvFlat_balanced
  · exact M.dualEvFlat_left a
  · exact M.dualEvFlat_right b

/-- The flat dual coevaluation is the flat matrix of a map of balanced words. -/
theorem coevB_exists : ∃ f : (⟨.empty⟩ : BalObj (dualLetters M)) ⟶
    ⟨.tensor (.letter true) (.letter false)⟩, bflat f = M.dualCoevFlat := by
  refine (exists_bflat_iff _).2 ⟨?_, fun a => ?_, fun b => ?_⟩
  · rw [bP_TD]
    exact (Matrix.mul_one _).trans M.dualCoevFlat_balanced
  · exact M.dualCoevFlat_left a
  · exact M.dualCoevFlat_right b

/-- The evaluation in the word category of `M` and `Mᵛ`. -/
def evB : (⟨.tensor (.letter false) (.letter true)⟩ : BalObj (dualLetters M)) ⟶ ⟨.empty⟩ :=
  Classical.choose M.evB_exists

/-- The flat matrix of the bimodule evaluation is the dual evaluation matrix. -/
theorem evB_flat : bflat M.evB = M.dualEvFlat := Classical.choose_spec M.evB_exists

/-- The coevaluation in the word category of `M` and `Mᵛ`. -/
def coevB : (⟨.empty⟩ : BalObj (dualLetters M)) ⟶ ⟨.tensor (.letter true) (.letter false)⟩ :=
  Classical.choose M.coevB_exists

/-- The flat matrix of the bimodule coevaluation is the dual coevaluation matrix. -/
theorem coevB_flat : bflat M.coevB = M.dualCoevFlat := Classical.choose_spec M.coevB_exists

/-- The adjoint of the left action matrix is the column form of the left actions of the basis. -/
theorem actL_adj_eq : (actL M)ᴴ = actLHF fun i => M.bim.left (F.b i) := by
  ext ⟨i, p⟩ m
  simp only [conjTranspose_apply, actL, actLHF, Matrix.of_apply]
  rw [← conjTranspose_apply, left_b_adj]

/-- The left action matrix absorbs the balancing projection of the regular bimodule with `M`. -/
theorem actL_bal : actL M * F.regular.balancing M.bim F.toSeparability = actL M := by
  rw [← actL_adj_mul, ← Matrix.mul_assoc, actL_mul_adj, Matrix.one_mul]

/-- The right action matrix absorbs the balancing projection of `M` with the regular bimodule. -/
theorem actR_bal : actR M * M.bim.balancing F.regular F.toSeparability = actR M := by
  rw [← actR_adj_mul, ← Matrix.mul_assoc, actR_mul_adj, Matrix.one_mul]

/-- The balancing projection of the empty word followed by `M` is the balancing projection of the
    regular bimodule with `M`. -/
theorem bP_ET : bP (dualLetters M) (Word.empty.tensor (.letter true)) =
    F.regular.balancing M.bim F.toSeparability := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The balancing projection of `M` followed by the empty word is the balancing projection of `M`
    with the regular bimodule. -/
theorem bP_TE : bP (dualLetters M) ((Word.letter true).tensor .empty) =
    M.bim.balancing F.regular F.toSeparability := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The flat matrix of the inverse left unitor of `M` is the adjoint left action map. -/
theorem flat_leftUnitor_inv : bflat (λ_ M.wT).inv = (actL M)ᴴ := by
  have e : (λ_ M.wT).inv = (BalObj.monoidalDagger (dualLetters M)).adjoint (λ_ M.wT).hom := rfl
  rw [e, bflat_adjoint, bflat_leftUnitor]
  have h : bActL M.wT * bP (dualLetters M) (Word.empty.tensor M.wT.word) = actL M := by
    have : bActL M.wT = actL M := by
      simp only [bActL, bQ, BimTree.Q, one_kronecker_one, conjTranspose_one, Matrix.mul_one,
        Matrix.one_mul]
      rfl
    rw [this, bP_ET]
    exact M.actL_bal
  rw [h]
  rfl

/-- The flat matrix of the right unitor of `M` is its right action matrix. -/
theorem flat_rightUnitor : bflat (ρ_ M.wT).hom = actR M := by
  rw [bflat_rightUnitor]
  have : bActR M.wT = actR M := by
    simp only [bActR, bQ, BimTree.Q, one_kronecker_one, conjTranspose_one, Matrix.mul_one,
      Matrix.one_mul]
    rfl
  rw [this, bP_TE]
  exact M.actR_bal

/-- The balancing projection of the target word fixes the flat matrix of a map. -/
theorem bP_mul_bflat {X Y : BalObj (dualLetters M)} (f : X ⟶ Y) :
    bP (dualLetters M) Y.word * bflat f = bflat f := by
  unfold bflat
  rw [← bQ_range, show bQ Y * (bQ Y)ᴴ * (bQ Y * mat (hom f) * (bQ X)ᴴ) =
    bQ Y * ((bQ Y)ᴴ * bQ Y) * mat (hom f) * (bQ X)ᴴ by simp only [Matrix.mul_assoc], bQ_iso,
    Matrix.mul_one]

/-- The balancing projection of the word `M ⊗ Mᵛ ⊗ M` as a sum of Kronecker products of actions of
    the basis. -/
theorem bP_TDT : bP (dualLetters M) (((Word.letter true).tensor (.letter false)).tensor
    (.letter true)) = ∑ l, (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (M.bim.left (F.b l))ᵀ) *
      ∑ m, M.bim.right (op (F.b m)) ⊗ₖ (M.bim.right (op (F.b m)))ᵀ) ⊗ₖ M.bim.left (F.b l) := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The word `(M Mᵛ) M`. -/
abbrev wTDT : Word Bool := ((Word.letter true).tensor (.letter false)).tensor (.letter true)
/-- The word `M (Mᵛ M)`. -/
abbrev wT_DT : Word Bool := (Word.letter true).tensor ((Word.letter false).tensor (.letter true))
/-- The word `K M`. -/
abbrev wET : Word Bool := Word.empty.tensor (.letter true)
/-- The word `M K`. -/
abbrev wTE : Word Bool := (Word.letter true).tensor .empty

/-- The flat coevaluation whiskered and cut down: `∑_l (l(b_j) l(b_l))_j ⊗ l(b_l)`. -/
def coevW : Matrix (balIx (dualLetters M) wTDT) (balIx (dualLetters M) wET) ℂ :=
  ∑ l, famCols (fun j => M.bim.left (F.b j) * M.bim.left (F.b l)) ⊗ₖ M.bim.left (F.b l)

/-- The flat evaluation whiskered: `1 ⊗ ev`. -/
def evW : Matrix (balIx (dualLetters M) wTE) (balIx (dualLetters M) wT_DT) ℂ :=
  (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ M.dualEvFlat

/-- The reassociation of the coordinates. -/
def assocW : Matrix (balIx (dualLetters M) wT_DT) (balIx (dualLetters M) wTDT) ℂ :=
  ofEquiv (Equiv.prodAssoc M.bim.ι M.bim.ι M.bim.ι)

/-- Key matrix identity for the coevaluation whiskered by `M`. -/
theorem coev_key : (∑ l, (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (M.bim.left (F.b l))ᵀ) *
      ∑ m, M.bim.right (op (F.b m)) ⊗ₖ (M.bim.right (op (F.b m)))ᵀ) ⊗ₖ M.bim.left (F.b l)) *
      (M.dualCoevFlat ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
    ∑ l, famCols (fun j => M.bim.left (F.b j) * M.bim.left (F.b l)) ⊗ₖ M.bim.left (F.b l) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, M.dualCoevFlat_balanced]
  unfold dualCoevFlat
  rw [kron_mul_famCols]
  simp only [Matrix.one_mul, transpose_transpose]

/-- The flat matrix of `coev ▷ M` is the matrix `coevW`. -/
theorem flat_coev_whisker : bflat (M.coevB ▷ M.wT) = M.coevW := by
  rw [← MonoidalCategory.tensorHom_id, bflat_tensor, coevB_flat, bflat_id]
  change bP (dualLetters M) wTDT * ((M.dualCoevFlat ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ) :
    Matrix (balIx (dualLetters M) wTDT) (balIx (dualLetters M) wET) ℂ)) = _
  have k := M.coev_key
  rw [← M.bP_TDT] at k
  exact k

/-- The flat matrix of `M ◁ ev` is the evaluation matrix followed by the balancing projection of
    the word. -/
theorem flat_ev_whisker : bflat (M.wT ◁ M.evB) = M.evW * bP (dualLetters M) wT_DT := by
  rw [← MonoidalCategory.id_tensorHom, bflat_tensor', evB_flat, bflat_id]
  rfl

/-- The flat matrix of the associator on `M ⊗ Mᵛ ⊗ M` is the reassociation matrix followed by the
    balancing projection. -/
theorem flat_assoc : bflat (α_ M.wT M.wD M.wT).hom = M.assocW * bP (dualLetters M) wTDT := by
  rw [bflat_associator]
  rfl

/-- **The snake identity on `M`** in the word category. -/
theorem snake_b : (λ_ M.wT).inv ≫ (M.coevB ▷ M.wT) ≫ (α_ M.wT M.wD M.wT).hom ≫
    (M.wT ◁ M.evB) ≫ (ρ_ M.wT).hom = 𝟙 M.wT := by
  apply bflat_injective
  have hα : bflat (α_ M.wT M.wD M.wT).hom * bflat (M.coevB ▷ M.wT) =
      M.assocW * bflat (M.coevB ▷ M.wT) := by
    rw [flat_assoc, Matrix.mul_assoc, bP_mul_bflat]
  have hev : bflat (M.wT ◁ M.evB) * bflat (α_ M.wT M.wD M.wT).hom =
      M.evW * bflat (α_ M.wT M.wD M.wT).hom := by
    rw [flat_ev_whisker, Matrix.mul_assoc, bP_mul_bflat]
  simp only [bflat_comp, Matrix.mul_assoc]
  rw [bflat_id]
  calc bflat (ρ_ M.wT).hom * (bflat (M.wT ◁ M.evB) * (bflat (α_ M.wT M.wD M.wT).hom *
        (bflat (M.coevB ▷ M.wT) * bflat (λ_ M.wT).inv)))
      = bflat (ρ_ M.wT).hom * ((bflat (M.wT ◁ M.evB) * bflat (α_ M.wT M.wD M.wT).hom) *
        bflat (M.coevB ▷ M.wT)) * bflat (λ_ M.wT).inv := by simp only [Matrix.mul_assoc]
    _ = bflat (ρ_ M.wT).hom * (M.evW * (bflat (α_ M.wT M.wD M.wT).hom *
        bflat (M.coevB ▷ M.wT))) * bflat (λ_ M.wT).inv := by
          rw [hev]; simp only [Matrix.mul_assoc]
    _ = bflat (ρ_ M.wT).hom * (M.evW * (M.assocW * bflat (M.coevB ▷ M.wT))) *
          bflat (λ_ M.wT).inv := by rw [hα]
    _ = 1 := by
        rw [flat_rightUnitor, flat_coev_whisker, flat_leftUnitor_inv, actL_adj_eq]
        exact snake_alg' (fun i => M.bim.left (F.b i)) (fun j => M.bim.right (op (F.b j)))
          (fun i j => M.bim.commute _ _) (M.sum_left_sq) (M.sum_right_sq)

/-- The flat matrix of a map absorbs the balancing projection of its source. -/
theorem bflat_mul_bP {X Y : BalObj (dualLetters M)} (f : X ⟶ Y) :
    bflat f * bP (dualLetters M) X.word = bflat f := by
  unfold bflat
  rw [← bQ_range, show bQ Y * mat (hom f) * (bQ X)ᴴ * (bQ X * (bQ X)ᴴ) =
    bQ Y * mat (hom f) * ((bQ X)ᴴ * bQ X) * (bQ X)ᴴ by simp only [Matrix.mul_assoc], bQ_iso,
    Matrix.mul_one]

/-- Balancing projections of words are self-adjoint. -/
theorem bP_adj (w : Word Bool) : (bP (dualLetters M) w)ᴴ = bP (dualLetters M) w := by
  have h := bQ_range (A := dualLetters M) ⟨w⟩
  rw [← h, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The word `(Mᵛ M) Mᵛ`. -/
abbrev wDTD : Word Bool := ((Word.letter false).tensor (.letter true)).tensor (.letter false)
/-- The word `Mᵛ (M Mᵛ)`. -/
abbrev wD_TD : Word Bool := (Word.letter false).tensor ((Word.letter true).tensor (.letter false))

/-- The balancing projection of the word `Mᵛ ⊗ M ⊗ Mᵛ`. -/
theorem bP_D_TD : bP (dualLetters M) wD_TD = ∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ
    ((M.bim.left (F.b l) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) *
      ∑ m, M.bim.right (op (F.b m)) ⊗ₖ (M.bim.right (op (F.b m)))ᵀ) := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- Key matrix identity for the coevaluation whiskered by `Mᵛ`. -/
theorem coevD_key : (∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ
    ((M.bim.left (F.b l) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) *
      ∑ m, M.bim.right (op (F.b m)) ⊗ₖ (M.bim.right (op (F.b m)))ᵀ)) *
      ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ M.dualCoevFlat) =
    ∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ famCols (fun j => M.bim.left (F.b l) * M.bim.left (F.b j)) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, M.dualCoevFlat_balanced]
  unfold dualCoevFlat
  rw [kron_mul_famCols]
  simp only [Matrix.mul_one, transpose_one]

/-- The flat coevaluation whiskered on the left by `Mᵛ`. -/
def coevDW : Matrix (balIx (dualLetters M) wD_TD)
    (balIx (dualLetters M) ((Word.letter false).tensor .empty)) ℂ :=
  ∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ famCols (fun j => M.bim.left (F.b l) * M.bim.left (F.b j))

/-- The flat evaluation whiskered on the right by `Mᵛ`. -/
def evDW : Matrix (balIx (dualLetters M) (Word.empty.tensor (.letter false)))
    (balIx (dualLetters M) wDTD) ℂ :=
  M.dualEvFlat ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)

/-- The inverse reassociation of the coordinates. -/
def assocDW : Matrix (balIx (dualLetters M) wDTD) (balIx (dualLetters M) wD_TD) ℂ :=
  ofEquiv (Equiv.prodAssoc M.bim.ι M.bim.ι M.bim.ι).symm

/-- The flat matrix of `Mᵛ ◁ coev`. -/
theorem flat_coevD_whisker : bflat (M.wD ◁ M.coevB) = M.coevDW := by
  rw [← MonoidalCategory.id_tensorHom, bflat_tensor, coevB_flat, bflat_id]
  change bP (dualLetters M) wD_TD * (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ M.dualCoevFlat :
    Matrix (balIx (dualLetters M) wD_TD) (balIx (dualLetters M)
      ((Word.letter false).tensor .empty)) ℂ)) = _
  have k := M.coevD_key
  rw [← M.bP_D_TD] at k
  exact k

/-- The flat matrix of `ev ▷ Mᵛ`. -/
theorem flat_evD_whisker : bflat (M.evB ▷ M.wD) =
    bP (dualLetters M) (Word.empty.tensor (.letter false)) * M.evDW := by
  rw [← MonoidalCategory.tensorHom_id, bflat_tensor, evB_flat, bflat_id]
  rfl

/-- The flat matrix of the inverse associator on `Mᵛ ⊗ M ⊗ Mᵛ`. -/
theorem flat_assocD_inv : bflat (α_ M.wD M.wT M.wD).inv =
    bP (dualLetters M) wDTD * M.assocDW := by
  have e : (α_ M.wD M.wT M.wD).inv =
    (BalObj.monoidalDagger (dualLetters M)).adjoint (α_ M.wD M.wT M.wD).hom := rfl
  rw [e, bflat_adjoint, bflat_associator, conjTranspose_mul, bP_adj, ofEquiv_adj]
  rfl

/-- The balancing projection of the empty word followed by `Mᵛ`. -/
theorem bP_ED : bP (dualLetters M) (Word.empty.tensor (.letter false)) =
    F.regular.balancing (dualObj M).bim F.toSeparability := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The balancing projection of `Mᵛ` followed by the empty word. -/
theorem bP_DE : bP (dualLetters M) ((Word.letter false).tensor .empty) =
    (dualObj M).bim.balancing F.regular F.toSeparability := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The flat matrix of the left unitor of `Mᵛ` is its left action map. -/
theorem flat_leftUnitor_D : bflat (λ_ M.wD).hom = actL (dualObj M) := by
  rw [bflat_leftUnitor]
  have : bActL M.wD = actL (dualObj M) := by
    simp only [bActL, bQ, BimTree.Q, one_kronecker_one, conjTranspose_one, Matrix.mul_one,
      Matrix.one_mul]
    rfl
  rw [this, bP_ED]
  exact (dualObj M).actL_bal

/-- The flat matrix of the inverse right unitor of `Mᵛ` is the adjoint right action map. -/
theorem flat_rightUnitor_inv_D : bflat (ρ_ M.wD).inv = (actR (dualObj M))ᴴ := by
  have e : (ρ_ M.wD).inv = (BalObj.monoidalDagger (dualLetters M)).adjoint (ρ_ M.wD).hom := rfl
  rw [e, bflat_adjoint, bflat_rightUnitor]
  have h : bActR M.wD * bP (dualLetters M) (M.wD.word.tensor .empty) = actR (dualObj M) := by
    have : bActR M.wD = actR (dualObj M) := by
      simp only [bActR, bQ, BimTree.Q, one_kronecker_one, conjTranspose_one, Matrix.mul_one,
        Matrix.one_mul]
      rfl
    rw [this, bP_DE]
    exact (dualObj M).actR_bal
  rw [h]
  rfl

/-- The adjoint right action matrix of the dual of `M` is the column form of the left actions of
    `M` on the basis. -/
theorem actR_dual_adj : (actR (dualObj M))ᴴ = actRDHF fun i => M.bim.left (F.b i) := by
  ext ⟨p, j⟩ m
  simp only [conjTranspose_apply, actR, actRDHF, Matrix.of_apply]
  change star (M.bim.left (F.b j) p m) = M.bim.left (F.b j) m p
  rw [show star (M.bim.left (F.b j) p m) = (M.bim.left (F.b j))ᴴ m p from rfl, left_b_adj]

/-- The left action on `Mᵛ` in the coordinates of the word `K Mᵛ`. -/
def actLDW : Matrix (balIx (dualLetters M) (.letter false))
    (balIx (dualLetters M) (Word.empty.tensor (.letter false))) ℂ := actL (dualObj M)

/-- **The snake identity on `Mᵛ`** in the word category. -/
theorem snake_db : (ρ_ M.wD).inv ≫ (M.wD ◁ M.coevB) ≫ (α_ M.wD M.wT M.wD).inv ≫
    (M.evB ▷ M.wD) ≫ (λ_ M.wD).hom = 𝟙 M.wD := by
  apply bflat_injective
  have hα : bflat (M.evB ▷ M.wD) * bflat (α_ M.wD M.wT M.wD).inv =
      bflat (M.evB ▷ M.wD) * M.assocDW := by
    rw [flat_assocD_inv, ← Matrix.mul_assoc]
    exact congrArg (· * M.assocDW) (M.bflat_mul_bP (M.evB ▷ M.wD))
  have hl : bflat (λ_ M.wD).hom * bflat (M.evB ▷ M.wD) =
      M.actLDW * M.evDW := by
    rw [flat_evD_whisker, ← Matrix.mul_assoc, flat_leftUnitor_D, bP_ED]
    exact congrArg (· * M.evDW) (dualObj M).actL_bal
  simp only [bflat_comp, Matrix.mul_assoc]
  rw [bflat_id]
  calc bflat (λ_ M.wD).hom * (bflat (M.evB ▷ M.wD) * (bflat (α_ M.wD M.wT M.wD).inv *
        (bflat (M.wD ◁ M.coevB) * bflat (ρ_ M.wD).inv)))
      = bflat (λ_ M.wD).hom * ((bflat (M.evB ▷ M.wD) * bflat (α_ M.wD M.wT M.wD).inv) *
        (bflat (M.wD ◁ M.coevB) * bflat (ρ_ M.wD).inv)) := by simp only [Matrix.mul_assoc]
    _ = (bflat (λ_ M.wD).hom * bflat (M.evB ▷ M.wD)) * (M.assocDW *
        (bflat (M.wD ◁ M.coevB) * bflat (ρ_ M.wD).inv)) := by
          rw [hα]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hl, flat_coevD_whisker, flat_rightUnitor_inv_D, actR_dual_adj]
        have := snakeD_alg (fun i => M.bim.left (F.b i)) (fun j => M.bim.right (op (F.b j)))
          (fun i j => M.bim.commute _ _) (M.sum_left_sq) (M.sum_right_sq)
        simp only [Matrix.mul_assoc] at this ⊢
        exact this

/-- The Gram of the evaluation: `ev ev^* = a` when the right trace of `M` is `a τ`. -/
theorem dualEvFlat_gram {a : ℂ} (htr : ∀ k : K, (M.bim.right (op k)).trace = a * F.τ k) :
    M.dualEvFlat * M.dualEvFlatᴴ = a • (1 : Matrix (Fin F.k) (Fin F.k) ℂ) := by
  ext i j
  have e : (M.dualEvFlat * M.dualEvFlatᴴ) i j =
      (M.bim.right (op (F.b i)) * M.bim.right (op (F.b j))).trace := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply, dualEvFlat, famRows_apply]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [show star (M.bim.right (op (F.b j)) s t) = (M.bim.right (op (F.b j)))ᴴ t s from rfl,
      right_b_adj]
  rw [e, ← map_mul, ← op_mul, htr, F.orthonormal, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- If the right trace of `M` is `a` times the reference trace, the evaluation has Gram `a`. -/
theorem evB_gram {a : ℂ} (htr : ∀ k : K, (M.bim.right (op k)).trace = a * F.τ k) :
    (BalObj.monoidalDagger (dualLetters M)).adjoint M.evB ≫ M.evB = a • 𝟙 _ := by
  apply bflat_injective
  rw [bflat_comp, bflat_adjoint, evB_flat]
  change M.dualEvFlat * M.dualEvFlatᴴ = bQ (⟨.empty⟩ : BalObj (dualLetters M)) *
    (a • (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) * (bQ (⟨.empty⟩ : BalObj (dualLetters M)))ᴴ
  rw [M.dualEvFlat_gram htr]
  simp [bQ, BimTree.Q]

/-- **The evaluation of the genuine dual** `ev : Mᵛ M → K` (Lemma 13.19). -/
def dualEv : dualObj M ⊗ M ⟶ 𝟙_ (BimCat F) := M.evB

/-- **The coevaluation of the genuine dual** `coev : K → M Mᵛ` (Lemma 13.19). -/
def dualCoev : 𝟙_ (BimCat F) ⟶ M ⊗ dualObj M := M.coevB

/-- **The snake identity on `M`**: `(coev ⊗ 1)(1 ⊗ ev) = 1_M`. -/
theorem dual_snake : (λ_ M).inv ≫ (M.dualCoev ▷ M) ≫ (α_ M (dualObj M) M).hom ≫
    (M ◁ M.dualEv) ≫ (ρ_ M).hom = 𝟙 M := M.snake_b

/-- **The snake identity on `Mᵛ`**: `(1 ⊗ coev)(ev ⊗ 1) = 1_(Mᵛ)`. -/
theorem dual_snakeD : (ρ_ (dualObj M)).inv ≫ (dualObj M ◁ M.dualCoev) ≫
    (α_ (dualObj M) M (dualObj M)).inv ≫ (M.dualEv ▷ dualObj M) ≫ (λ_ (dualObj M)).hom =
      𝟙 (dualObj M) := M.snake_db

/-- **The Gram of the evaluation** is `a` when the right trace of `M` is `a τ` (the constant
rank of Lemma 15.16). -/
theorem dualEv_gram {a : ℂ} (htr : ∀ k : K, (M.bim.right (op k)).trace = a * F.τ k) :
    bimMonoidalDagger.adjoint M.dualEv ≫ M.dualEv = a • 𝟙 (𝟙_ (BimCat F)) := M.evB_gram htr

end BimCat

end SymPlGH.Evaluation.Odd.Chains
