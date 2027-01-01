module

public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# Sequential passage through a product of cables

A carrier passes the second cable and then the first. In blocks
indexed by the cable colours this is an ordinary ordered matrix
product. Rectangular operators natural for the two passages are
natural for the resulting product passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V Y : Type*}

/-- The carrier operator with the two cable labels fixed. -/
def passageBlock (P : Matrix (Y × U) (U × Y) ℂ) (output input : U) : Matrix Y Y ℂ :=
  fun y z => P (y, output) (input, z)

variable [Fintype U] [Fintype V] [Fintype Y] [DecidableEq Y]

local notation "I" => (1 : Matrix Y Y ℂ)

/-- A cable operator is natural for two passages exactly when it intertwines their blocks. -/
theorem matrixPassNatural_iff_block (source : Matrix (Y × U) (U × Y) ℂ)
    (target : Matrix (Y × V) (V × Y) ℂ) (M : Matrix V U ℂ) :
    MatrixPassNatural source target M ↔
    ∀ v u, (∑ w : V, M w u • passageBlock target v w) =
      ∑ w : U, M v w • passageBlock source w u := by
  have left (v : V) (u : U) (y z : Y) :
      (target * (M ⊗ₖ I)) (y, v) (u, z) = (∑ w : V, M w u • passageBlock target v w) y z := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock]
    apply Finset.sum_congr rfl
    intro w _
    simp [mul_comm]
  have right (v : V) (u : U) (y z : Y) :
      ((I ⊗ₖ M) * source) (y, v) (u, z) = (∑ w : U, M v w • passageBlock source w u) y z := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, passageBlock]
    apply Finset.sum_congr rfl
    intro w _
    simp
  constructor
  · intro natural v u
    ext y z
    rw [← left, ← right]
    exact congrFun (congrFun natural (y, v)) (u, z)
  · intro blocks
    unfold MatrixPassNatural
    ext ⟨y, v⟩ ⟨u, z⟩
    rw [left, right, blocks v u]

variable {S T : Type*}

/-- The carrier passes the right cable followed by the left cable. -/
def successiveCablePassage (left : Matrix (Y × U) (U × Y) ℂ)
    (right : Matrix (Y × S) (S × Y) ℂ) :
    Matrix (Y × (U × S)) ((U × S) × Y) ℂ :=
  fun a b => (passageBlock left a.2.1 b.1.1 * passageBlock right a.2.2 b.1.2) a.1 b.2

omit [Fintype U] [Fintype V] [DecidableEq Y] in
/-- The block of the successive passage is the product of the blocks of the two passages. -/
theorem passageBlock_successiveCablePassage
    (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × S) (S × Y) ℂ)
    (u v : U) (s t : S) :
    passageBlock (successiveCablePassage left right) (u, s) (v, t) =
      passageBlock left u v * passageBlock right s t :=
  rfl

variable [Fintype S] [Fintype T]

omit [DecidableEq Y] in
/-- Scalar-weighted sums separate the two factors of a block product. -/
theorem scalar_block_product {A B : Type*} [Fintype A] [Fintype B]
    (c : A → ℂ) (d : B → ℂ) (F : A → Matrix Y Y ℂ) (G : B → Matrix Y Y ℂ) :
    (∑ w : A × B, (c w.1 * d w.2) • (F w.1 * G w.2)) =
      (∑ a : A, c a • F a) * (∑ b : B, d b • G b) := by
  rw [Fintype.sum_prod_type, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [mul_comm (c _) (d _)]

/-- Naturality of the two rectangular maps gives naturality for
their tensor product with the successive passage. -/
theorem MatrixPassNatural.kronecker
    {sourceL : Matrix (Y × U) (U × Y) ℂ} {targetL : Matrix (Y × V) (V × Y) ℂ}
    {sourceR : Matrix (Y × S) (S × Y) ℂ} {targetR : Matrix (Y × T) (T × Y) ℂ}
    {M : Matrix V U ℂ} {N : Matrix T S ℂ}
    (left : MatrixPassNatural sourceL targetL M) (right : MatrixPassNatural sourceR targetR N) :
    MatrixPassNatural (successiveCablePassage sourceL sourceR)
      (successiveCablePassage targetL targetR) (M ⊗ₖ N) := by
  rw [matrixPassNatural_iff_block] at left right ⊢
  rintro ⟨v, t⟩ ⟨u, s⟩
  change (∑ w : V × T, (M w.1 u * N w.2 s) •
      (passageBlock targetL v w.1 * passageBlock targetR t w.2)) =
    ∑ w : U × S, (M v w.1 * N t w.2) • (passageBlock sourceL w.1 u * passageBlock sourceR w.2 s)
  rw [scalar_block_product (fun w : V => M w u) (fun w : T => N w s)
      (passageBlock targetL v) (passageBlock targetR t),
    scalar_block_product (fun w : U => M v w) (fun w : S => N t w)
      (fun w => passageBlock sourceL w u) (fun w => passageBlock sourceR w s),
    left v u, right t s]

end SymPlGH.CopyPartition
