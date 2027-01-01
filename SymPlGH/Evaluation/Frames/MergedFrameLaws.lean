module

public import SymPlGH.Evaluation.Frames.MergedFrame

/-!
# The laws of a merged frame used by the member frame

See Lemma 13.19.

For a merged frame `MF` with compressed product `m = Fr.mul`, merges `z c j` (right multiplications by the images
`γ_j(c)`) and left merges `slotLeft c j`:

* the products of compressed vectors: `m(ιᴴ ⊗ ιᴴ) = ιᴴ m_frame` (`compMul_frameCols`), the product of two compressed
  frame vectors (`mul_frameCol_frameCol`) and the lift of a compressed product (`iota_mul`);
* the merges act on the right factor of a product (`z_mul_columnTensor`, `mul_lineProd_right`), their adjoints too
  (`lineProd_adj_mul`, by the adjoint law of the codes), left and right merges commute (`slotLeft_mul_z`,
  `leftRev_mul_lineProd`), and merged lines read through a product on the left give the forward product of left
  merges (`mul_lineProd_left`);
* merged lines pass a compressed frame vector by the passage of the block of lines through the frame
  (`lineProd_pass`);
* the full-frame multiplications by a state compress to the multiplications by the compressed state
  (`frameLeft_compress`, `frameRight_compress`), so the full-frame merges of the images compress to the merges
  (`slotState_left`, `slotState_right`, and their ordered products `iota_frameLeftRev`, `iota_frameRightFwd`), and
  they absorb the regular projection (`absorb_left`, `absorb_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

namespace MergedFrame

section Helpers

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Entrywise formula for a multiplication with a vector inserted on the left input. -/
theorem mul_insertLeft_apply (M : Matrix X (X × X) ℂ) (z : Matrix X Unit ℂ) (t b : X) :
    (M * insertLeftUnit z) t b = ∑ a, M t (a, b) * z a () := by
  simp only [insertLeftUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entrywise formula for a multiplication with a vector inserted on the right input. -/
theorem mul_insertRight_apply (M : Matrix X (X × X) ℂ) (z : Matrix X Unit ℂ) (t b : X) :
    (M * insertRightUnit z) t b = ∑ a, M t (b, a) * z a () := by
  simp only [insertRightUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- Right multiplication applied to a vector is the product with the vector on the right. -/
theorem mulRight_vec (m : Matrix X (X × X) ℂ) (u w : Matrix X Unit ℂ) :
    (m * insertRightUnit u) * w = m * columnTensor w u := by
  rw [Matrix.mul_assoc, insertRightUnit_mul_column]

/-- Left multiplication applied to a vector is the product with the vector on the left. -/
theorem mulLeft_vec (m : Matrix X (X × X) ℂ) (u w : Matrix X Unit ℂ) :
    (m * insertLeftUnit u) * w = m * columnTensor u w := by
  rw [Matrix.mul_assoc, insertLeftUnit_mul_column]

/-- A fourfold finite sum can be reordered from `t, d, a, c` to `a, c, d, t`. -/
theorem sum_four_swap {α : Type} [Fintype α] (f : α → α → α → α → ℂ) :
    ∑ t, ∑ d, ∑ a, ∑ c, f t d a c = ∑ a, ∑ c, ∑ d, ∑ t, f t d a c := by
  calc ∑ t, ∑ d, ∑ a, ∑ c, f t d a c = ∑ d, ∑ t, ∑ a, ∑ c, f t d a c := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ t, ∑ c, f t d a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ t, f t d a c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ t, f t d a c := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ t, f t d a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The column tensor is additive in its right factor. -/
theorem colTensor_sum_right {Y Z ι' : Type} (v : Matrix Y Unit ℂ) (s : Finset ι') (w : ι' → Matrix Z Unit ℂ) :
    columnTensor v (∑ a ∈ s, w a) = ∑ a ∈ s, columnTensor v (w a) := by
  ext ⟨y, z⟩ ⟨⟩
  simp only [columnTensor_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The column tensor is additive in its left factor. -/
theorem colTensor_sum_left {Y Z ι' : Type} (v : Matrix Z Unit ℂ) (s : Finset ι') (w : ι' → Matrix Y Unit ℂ) :
    columnTensor (∑ a ∈ s, w a) v = ∑ a ∈ s, columnTensor (w a) v := by
  ext ⟨y, z⟩ ⟨⟩
  simp only [columnTensor_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The column tensor is homogeneous in its right factor. -/
theorem colTensor_smul_right {Y Z : Type} (v : Matrix Y Unit ℂ) (s : ℂ) (w : Matrix Z Unit ℂ) :
    columnTensor v (s • w) = s • columnTensor v w := by
  ext ⟨y, z⟩ ⟨⟩
  simp only [columnTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The column tensor is homogeneous in its left factor. -/
theorem colTensor_smul_left {Y Z : Type} (v : Matrix Z Unit ℂ) (s : ℂ) (w : Matrix Y Unit ℂ) :
    columnTensor (s • w) v = s • columnTensor w v := by
  ext ⟨y, z⟩ ⟨⟩
  simp only [columnTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Two matrices agreeing on all columns are equal. -/
theorem ext_cols {I J : Type} [Fintype J] [DecidableEq J] {A B : Matrix I J ℂ}
    (h : ∀ w : Matrix J Unit ℂ, A * w = B * w) : A = B := by
  ext r t
  have e := congrFun (congrFun (h (basisCol t)) r) ()
  simpa [Matrix.mul_apply, basisCol] using e

/-- A matrix applied to the column tensor of two basis vectors is its column at `(a, b)`. -/
theorem mul_colTensor_basis {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix C (A × B) ℂ) (a : A) (b : B) :
    M * columnTensor (basisCol a) (basisCol b) = Matrix.of fun i _ => M i (a, b) := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, basisCol, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A column on a product expanded in the basis. -/
theorem col_eq_sum_colTensor {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (v : Matrix (A × B) Unit ℂ) :
    v = ∑ a, ∑ b, v (a, b) () • columnTensor (basisCol a) (basisCol b) := by
  ext ⟨a, b⟩ ⟨⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, columnTensor_apply, basisCol, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-! ### The compressed product -/

/-- **The compressed product is associative**, as vectors: `v (w u) = (v w) u`. -/
theorem mul_columnTensor_assoc (v w u : Matrix (Fin k) Unit ℂ) :
    MF.Fr.mul * columnTensor v (MF.Fr.mul * columnTensor w u) =
      MF.Fr.mul * columnTensor (MF.Fr.mul * columnTensor v w) u := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  have key := fun a c d => MF.Fr.mul_assoc i a c d
  calc ∑ a, ∑ b, ∑ c, ∑ d, MF.Fr.mul i (a, b) * (v a () * (MF.Fr.mul b (c, d) * (w c () * u d ())))
      = ∑ a, ∑ c, ∑ d, v a () * w c () * u d () * ∑ t, MF.Fr.mul i (a, t) * MF.Fr.mul t (c, d) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ c, ∑ d, v a () * w c () * u d () * ∑ t, MF.Fr.mul i (t, d) * MF.Fr.mul t (a, c) := by
        simp only [key]
    _ = _ := by
        rw [sum_four_swap]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- **The compressed product of compressed frame vectors** (Lemma 13.19, the regular projection central):
`m (ιᴴ ⊗ ιᴴ) = ιᴴ m_frame`. -/
theorem compMul_frameCols : MF.Fr.mul * (MF.ιᴴ ⊗ₖ MF.ιᴴ) = MF.ιᴴ * MF.frameMul := by
  have hQ : MF.ιᴴ * (MF.ι * MF.ιᴴ) = MF.ιᴴ := by rw [← Matrix.mul_assoc, MF.iso, Matrix.one_mul]
  have split : (MF.ι ⊗ₖ MF.ι) * (MF.ιᴴ ⊗ₖ MF.ιᴴ) =
      ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix MF.T MF.T ℂ)) * ((1 : Matrix MF.T MF.T ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [MF.mul_eq, Matrix.mul_assoc, split]
  calc MF.ιᴴ * MF.frameMul * (((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix MF.T MF.T ℂ)) *
        ((1 : Matrix MF.T MF.T ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)))
      = MF.ιᴴ * (MF.frameMul * ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix MF.T MF.T ℂ))) *
        ((1 : Matrix MF.T MF.T ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) := by simp only [Matrix.mul_assoc]
    _ = MF.ιᴴ * (MF.ι * MF.ιᴴ) * (MF.frameMul * ((1 : Matrix MF.T MF.T ℂ) ⊗ₖ (MF.ι * MF.ιᴴ))) := by
        rw [MF.regular_left]; simp only [Matrix.mul_assoc]
    _ = MF.ιᴴ * MF.frameMul := by
        rw [MF.regular_right, hQ, ← Matrix.mul_assoc, hQ]

/-- The frame column of `t` is the adjoint frame inclusion applied to the frame state indicator of
    `t`. -/
theorem frameCol_eq (t : MF.T) : MF.frameCol t = MF.ιᴴ * frameStateCol (fun t' => if t' = t then 1 else 0) := by
  ext r ⟨⟩
  simp [frameCol, frameColOf, frameStateCol, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The frame column of `t` is the adjoint frame inclusion applied to the basis vector of `t`. -/
theorem frameCol_eq_basis (t : MF.T) : MF.frameCol t = MF.ιᴴ * basisCol t :=
  MF.frameCol_eq t

/-- **The product of two compressed frame vectors** is the compression of their frame product. -/
theorem mul_frameCol_frameCol (t₁ t₂ : MF.T) :
    MF.Fr.mul * columnTensor (MF.frameCol t₁) (MF.frameCol t₂) = ∑ t, MF.frameMul t (t₁, t₂) • MF.frameCol t := by
  ext r ⟨⟩
  have hr := congrFun (congrFun MF.compMul_frameCols r) (t₁, t₂)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply] at hr
  simp only [Matrix.mul_apply, frameCol, frameColOf, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, columnTensor_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type] at hr
  exact hr.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)

/-- **The lift of a compressed product is the frame product of the lifts** (the regular projection central). -/
theorem iota_mul (a b : Matrix (Fin k) Unit ℂ) :
    MF.ι * (MF.Fr.mul * columnTensor a b) = MF.frameMul * columnTensor (MF.ι * a) (MF.ι * b) := by
  rw [MF.mul_eq]
  calc MF.ι * (MF.ιᴴ * MF.frameMul * (MF.ι ⊗ₖ MF.ι) * columnTensor a b)
      = MF.ι * MF.ιᴴ * MF.frameMul * ((MF.ι ⊗ₖ MF.ι) * columnTensor a b) := by
        simp only [Matrix.mul_assoc]
    _ = MF.frameMul * (((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix MF.T MF.T ℂ)) * ((MF.ι ⊗ₖ MF.ι) * columnTensor a b)) := by
        rw [← MF.regular_left, Matrix.mul_assoc]
    _ = _ := by
        rw [kronecker_mul_columnTensor, kronecker_mul_columnTensor, Matrix.one_mul, ← Matrix.mul_assoc,
          Matrix.mul_assoc MF.ι, MF.iso, Matrix.mul_one]

/-- The unit of the regular part as a column. -/
def unitCol : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => MF.Fr.unit i

/-- **`m(η ⊗ y) = y`.** -/
theorem leftUnit_one : MF.Fr.mul * insertLeftUnit MF.unitCol = 1 := by
  ext i b
  rw [mul_insertLeft_apply]
  have h := MF.Fr.unit_mul i b
  simp only [unitCol, Matrix.of_apply, Matrix.one_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **`m(y ⊗ η) = y`.** -/
theorem rightUnit_one : MF.Fr.mul * insertRightUnit MF.unitCol = 1 := by
  ext i a
  rw [mul_insertRight_apply]
  have h := MF.Fr.mul_unit i a
  simp only [unitCol, Matrix.of_apply, Matrix.one_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-! ### The merges -/

/-- The merge `z c j` applied to `w` is the frame multiplication applied to `w` tensored with the
    image `image c j`. -/
theorem z_mul (c : MF.P) (j : MF.Q) (w : Matrix (Fin k) Unit ℂ) :
    MF.z c j * w = MF.Fr.mul * columnTensor w (MF.image c j) :=
  mulRight_vec _ _ _

/-- The left slot map applied to `w` is the frame multiplication on the image tensored with `w`. -/
theorem slotLeft_mul (c : MF.P) (j : MF.Q) (w : Matrix (Fin k) Unit ℂ) :
    MF.slotLeft c j * w = MF.Fr.mul * columnTensor (MF.image c j) w :=
  mulLeft_vec _ _ _

/-- **A merge acts on the right factor of the compressed product.** -/
theorem z_mul_columnTensor (c : MF.P) (j : MF.Q) (a b : Matrix (Fin k) Unit ℂ) :
    MF.z c j * (MF.Fr.mul * columnTensor a b) = MF.Fr.mul * columnTensor a (MF.z c j * b) := by
  rw [z_mul, z_mul]
  exact (MF.mul_columnTensor_assoc a b _).symm

/-- **Merged lines act on the right factor of the compressed product**: `m(a ⊗ Λ(x) b) = Λ(x) m(a ⊗ b)`. -/
theorem mul_lineProd_right : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (a b : Matrix (Fin k) Unit ℂ),
    MF.Fr.mul * columnTensor a (MF.merges.lineProd x js * b) = MF.merges.lineProd x js * (MF.Fr.mul * columnTensor a b)
  | 0, x, js, a, b => by rw [LineMerges.lineProd_zero, Matrix.one_mul, Matrix.one_mul]
  | p + 1, x, js, a, b => by
    rw [LineMerges.lineProd_succ, merges_z_apply, Matrix.mul_assoc, mul_lineProd_right (Fin.tail x) (Fin.tail js),
      ← MF.z_mul_columnTensor, Matrix.mul_assoc]

/-- **The adjoint of a merge acts on the right factor of the compressed product** (the adjoint law of the codes). -/
theorem z_adj_mul_columnTensor (c : MF.P) (j : MF.Q) (a b : Matrix (Fin k) Unit ℂ) :
    (MF.z c j)ᴴ * (MF.Fr.mul * columnTensor a b) = MF.Fr.mul * columnTensor a ((MF.z c j)ᴴ * b) := by
  have hadj : (MF.z c j)ᴴ = ∑ c', MF.lineAdj c c' • MF.z c' j := MF.frobLaws.adj c j
  rw [hadj]
  simp only [Matrix.sum_mul, Matrix.smul_mul, colTensor_sum_right, colTensor_smul_right, Matrix.mul_sum,
    Matrix.mul_smul, MF.z_mul_columnTensor]

/-- **The adjoint of the merges of a block acts on the right factor of the compressed product.** -/
theorem lineProd_adj_mul : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (a b : Matrix (Fin k) Unit ℂ),
    (MF.merges.lineProd x js)ᴴ * (MF.Fr.mul * columnTensor a b) =
      MF.Fr.mul * columnTensor a ((MF.merges.lineProd x js)ᴴ * b)
  | 0, x, js, a, b => by rw [LineMerges.lineProd_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul]
  | p + 1, x, js, a, b => by
    rw [LineMerges.lineProd_succ, merges_z_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      lineProd_adj_mul (Fin.tail x) (Fin.tail js), MF.z_adj_mul_columnTensor, Matrix.mul_assoc]

/-- **The lift of the adjoint merges of a product**: `ι Λᴴ m(a ⊗ b) = m_frame(ι a ⊗ ι Λᴴ b)`. -/
theorem iota_lineProd_adj_mul {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (a b : Matrix (Fin k) Unit ℂ) :
    MF.ι * ((MF.merges.lineProd x js)ᴴ * (MF.Fr.mul * columnTensor a b)) =
      MF.frameMul * columnTensor (MF.ι * a) (MF.ι * ((MF.merges.lineProd x js)ᴴ * b)) := by
  rw [MF.lineProd_adj_mul, MF.iota_mul]

/-- **Left and right merges commute** (associativity). -/
theorem slotLeft_mul_z (c c' : MF.P) (i j : MF.Q) : MF.slotLeft c i * MF.z c' j = MF.z c' j * MF.slotLeft c i := by
  refine ext_cols fun w => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, z_mul, slotLeft_mul, slotLeft_mul, z_mul, MF.mul_columnTensor_assoc]

/-- **A left merge commutes with the merges of a block.** -/
theorem slotLeft_mul_lineProd (c : MF.P) (i : MF.Q) : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q),
    MF.slotLeft c i * MF.merges.lineProd x js = MF.merges.lineProd x js * MF.slotLeft c i
  | 0, x, js => by rw [LineMerges.lineProd_zero, Matrix.mul_one, Matrix.one_mul]
  | p + 1, x, js => by
    rw [LineMerges.lineProd_succ, merges_z_apply]
    calc MF.slotLeft c i * (MF.merges.lineProd (Fin.tail x) (Fin.tail js) * MF.z (x 0) (js 0))
        = MF.slotLeft c i * MF.merges.lineProd (Fin.tail x) (Fin.tail js) * MF.z (x 0) (js 0) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = MF.merges.lineProd (Fin.tail x) (Fin.tail js) * (MF.slotLeft c i * MF.z (x 0) (js 0)) := by
          rw [slotLeft_mul_lineProd c i (Fin.tail x) (Fin.tail js), Matrix.mul_assoc]
      _ = _ := by rw [MF.slotLeft_mul_z, Matrix.mul_assoc]

/-- The forward product of the left merges of a block, line `0` first: `L(x_0) L(x_1) ⋯`. -/
def leftFwd : ∀ {p : ℕ}, (Fin p → MF.P) → (Fin p → MF.Q) → Matrix (Fin k) (Fin k) ℂ
  | 0, _, _ => 1
  | _ + 1, x, js => MF.slotLeft (x 0) (js 0) * leftFwd (Fin.tail x) (Fin.tail js)

/-- The reverse product of the left merges of a block, line `0` last: `⋯ L(x_1) L(x_0)`. -/
def leftRev : ∀ {p : ℕ}, (Fin p → MF.P) → (Fin p → MF.Q) → Matrix (Fin k) (Fin k) ℂ
  | 0, _, _ => 1
  | _ + 1, x, js => leftRev (Fin.tail x) (Fin.tail js) * MF.slotLeft (x 0) (js 0)

/-- The forward product of the merges of a block, line `0` first. -/
def zFwd : ∀ {p : ℕ}, (Fin p → MF.P) → (Fin p → MF.Q) → Matrix (Fin k) (Fin k) ℂ
  | 0, _, _ => 1
  | _ + 1, x, js => MF.z (x 0) (js 0) * zFwd (Fin.tail x) (Fin.tail js)

/-- **The left merges of a list commute with the merges of a block.** -/
theorem leftRev_mul_lineProd : ∀ {W : ℕ} (c : Fin W → MF.P) (b : Fin W → MF.Q) {p : ℕ} (x : Fin p → MF.P)
    (js : Fin p → MF.Q), MF.leftRev c b * MF.merges.lineProd x js = MF.merges.lineProd x js * MF.leftRev c b
  | 0, c, b, p, x, js => by
    show 1 * MF.merges.lineProd x js = MF.merges.lineProd x js * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | W + 1, c, b, p, x, js => by
    show MF.leftRev (Fin.tail c) (Fin.tail b) * MF.slotLeft (c 0) (b 0) * MF.merges.lineProd x js =
      MF.merges.lineProd x js * (MF.leftRev (Fin.tail c) (Fin.tail b) * MF.slotLeft (c 0) (b 0))
    rw [Matrix.mul_assoc, MF.slotLeft_mul_lineProd, ← Matrix.mul_assoc,
      leftRev_mul_lineProd (Fin.tail c) (Fin.tail b) x js, Matrix.mul_assoc]

/-- **Merged lines read through a product on the left give the forward product of left merges**:
`m(Λ(x) v ⊗ y) = L_v L(x_0) ⋯ L(x_(p-1)) y`. -/
theorem mul_lineProd_left : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (v y : Matrix (Fin k) Unit ℂ),
    MF.Fr.mul * columnTensor (MF.merges.lineProd x js * v) y =
      (MF.Fr.mul * insertLeftUnit v) * (MF.leftFwd x js * y)
  | 0, x, js, v, y => by
    rw [LineMerges.lineProd_zero, Matrix.one_mul]
    show MF.Fr.mul * columnTensor v y = (MF.Fr.mul * insertLeftUnit v) * (1 * y)
    rw [Matrix.one_mul]
    exact (mulLeft_vec _ _ _).symm
  | p + 1, x, js, v, y => by
    rw [LineMerges.lineProd_succ, merges_z_apply, Matrix.mul_assoc, mul_lineProd_left (Fin.tail x) (Fin.tail js)]
    show (MF.Fr.mul * insertLeftUnit (MF.z (x 0) (js 0) * v)) * (MF.leftFwd (Fin.tail x) (Fin.tail js) * y) =
      (MF.Fr.mul * insertLeftUnit v) * (MF.slotLeft (x 0) (js 0) * MF.leftFwd (Fin.tail x) (Fin.tail js) * y)
    rw [mulLeft_vec, Matrix.mul_assoc (MF.slotLeft (x 0) (js 0)), mulLeft_vec, slotLeft_mul,
      MF.mul_columnTensor_assoc, ← z_mul]

/-- **A forward product of merges acts on the right factor of the compressed product.** -/
theorem mul_zFwd_right : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (a b : Matrix (Fin k) Unit ℂ),
    MF.Fr.mul * columnTensor a (MF.zFwd x js * b) = MF.zFwd x js * (MF.Fr.mul * columnTensor a b)
  | 0, x, js, a, b => by
    show MF.Fr.mul * columnTensor a (1 * b) = 1 * (MF.Fr.mul * columnTensor a b)
    rw [Matrix.one_mul, Matrix.one_mul]
  | p + 1, x, js, a, b => by
    show MF.Fr.mul * columnTensor a (MF.z (x 0) (js 0) * MF.zFwd (Fin.tail x) (Fin.tail js) * b) =
      MF.z (x 0) (js 0) * MF.zFwd (Fin.tail x) (Fin.tail js) * (MF.Fr.mul * columnTensor a b)
    rw [Matrix.mul_assoc (MF.z (x 0) (js 0)), ← MF.z_mul_columnTensor, mul_zFwd_right (Fin.tail x) (Fin.tail js),
      Matrix.mul_assoc]

/-! ### Merged lines pass the frame -/

/-- The frame multiplication of a slot image with a frame column, expanded in slot images. -/
theorem image_pass' (c : MF.P) (j : MF.Q) (t : MF.T) :
    MF.Fr.mul * columnTensor (MF.image c j) (MF.frameCol t) =
      ∑ c', ∑ t', MF.linePass c' t' c t • (MF.Fr.mul * columnTensor (MF.frameCol t') (MF.image c' j)) :=
  MF.image_pass c j t

/-- **Merged lines pass a compressed frame vector** (Lemma 13.19): with `Λ` the merges of the lines `x` into the
places `js`, `m(Λ(x) v ⊗ ι_t) = Σ cablePass x' t' x t · Λ(x') m(v ⊗ ι_{t'})`. -/
theorem lineProd_pass : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (v : Matrix (Fin k) Unit ℂ) (t : MF.T),
    MF.Fr.mul * columnTensor (MF.merges.lineProd x js * v) (MF.frameCol t) =
      ∑ x', ∑ t', MF.cablePass p x' t' x t •
        (MF.merges.lineProd x' js * (MF.Fr.mul * columnTensor v (MF.frameCol t')))
  | 0, x, js, v, t => by
    rw [Fintype.sum_unique]
    simp only [cablePass, lineCable, LineMerges.lineProd_zero, Matrix.one_mul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | p + 1, x, js, v, t => by
    have ih := fun t'' => lineProd_pass (Fin.init x) (Fin.init js) v t''
    rw [LineMerges.lineProd_snoc, merges_z_apply, Matrix.mul_assoc, z_mul, ← MF.mul_columnTensor_assoc,
      MF.image_pass']
    simp only [colTensor_sum_right, colTensor_smul_right, Matrix.mul_sum, Matrix.mul_smul]
    have step : ∀ c' t'', MF.Fr.mul * columnTensor (MF.merges.lineProd (Fin.init x) (Fin.init js) * v)
        (MF.Fr.mul * columnTensor (MF.frameCol t'') (MF.image c' (js (Fin.last p)))) =
        MF.z c' (js (Fin.last p)) * (MF.Fr.mul * columnTensor (MF.merges.lineProd (Fin.init x) (Fin.init js) * v)
          (MF.frameCol t'')) := fun c' t'' => by rw [MF.mul_columnTensor_assoc, z_mul]
    simp only [step, ih, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv (fun _ => MF.P)).sum_comp, Fintype.sum_prod_type]
    simp only [cablePass, lineCable, Finset.sum_smul, LineMerges.lineProd_snoc, merges_z_apply, Matrix.mul_assoc,
      Fin.snocEquiv_apply, Fin.snoc_last]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_comm]
    simp only [Fin.init_snoc]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-! ### The full-frame merges -/

/-- **A full-frame left multiplication read through the regular coordinates** is the compressed left multiplication by
the compressed state: `ιᴴ m_frame(w ⊗ ·) = m(ιᴴ w ⊗ ·) ιᴴ`. -/
theorem frameLeft_compress (w : Matrix MF.T Unit ℂ) :
    MF.ιᴴ * (MF.frameMul * insertLeftUnit w) = (MF.Fr.mul * insertLeftUnit (MF.ιᴴ * w)) * MF.ιᴴ := by
  refine ext_cols fun u => ?_
  calc MF.ιᴴ * (MF.frameMul * insertLeftUnit w) * u
      = MF.ιᴴ * MF.frameMul * columnTensor w u := by
        rw [Matrix.mul_assoc MF.ιᴴ, mulLeft_vec, Matrix.mul_assoc MF.ιᴴ]
    _ = MF.Fr.mul * columnTensor (MF.ιᴴ * w) (MF.ιᴴ * u) := by
        rw [← MF.compMul_frameCols, Matrix.mul_assoc, kronecker_mul_columnTensor]
    _ = _ := by rw [Matrix.mul_assoc (MF.Fr.mul * insertLeftUnit (MF.ιᴴ * w)) MF.ιᴴ u, mulLeft_vec]

/-- **A full-frame right multiplication read through the regular coordinates** is the compressed right multiplication
by the compressed state. -/
theorem frameRight_compress (w : Matrix MF.T Unit ℂ) :
    MF.ιᴴ * (MF.frameMul * insertRightUnit w) = (MF.Fr.mul * insertRightUnit (MF.ιᴴ * w)) * MF.ιᴴ := by
  refine ext_cols fun u => ?_
  calc MF.ιᴴ * (MF.frameMul * insertRightUnit w) * u
      = MF.ιᴴ * MF.frameMul * columnTensor u w := by
        rw [Matrix.mul_assoc MF.ιᴴ, mulRight_vec, Matrix.mul_assoc MF.ιᴴ]
    _ = MF.Fr.mul * columnTensor (MF.ιᴴ * u) (MF.ιᴴ * w) := by
        rw [← MF.compMul_frameCols, Matrix.mul_assoc, kronecker_mul_columnTensor]
    _ = _ := by rw [Matrix.mul_assoc (MF.Fr.mul * insertRightUnit (MF.ιᴴ * w)) MF.ιᴴ u, mulRight_vec]

/-- The full-frame left merge of a line into a place: the left multiplication by its image in the full frame. -/
def frameLeft (c : MF.P) (i : MF.Q) : Matrix MF.T MF.T ℂ :=
  MF.frameMul * insertLeftUnit (frameStateCol (MF.slotState c i))

/-- The full-frame right merge of a line into a place. -/
def frameRight (c : MF.P) (i : MF.Q) : Matrix MF.T MF.T ℂ :=
  MF.frameMul * insertRightUnit (frameStateCol (MF.slotState c i))

/-- **The full-frame left merge compresses to the left merge.** -/
theorem slotState_left (c : MF.P) (i : MF.Q) : MF.ιᴴ * MF.frameLeft c i = MF.slotLeft c i * MF.ιᴴ := by
  rw [frameLeft, frameLeft_compress, ← MF.image_eq]
  rfl

/-- **The full-frame right merge compresses to the merge.** -/
theorem slotState_right (c : MF.P) (i : MF.Q) : MF.ιᴴ * MF.frameRight c i = MF.z c i * MF.ιᴴ := by
  rw [frameRight, frameRight_compress, ← MF.image_eq]
  rfl

/-- The reverse product of the full-frame left merges of a block, line `0` last. -/
def frameLeftRev : ∀ {p : ℕ}, (Fin p → MF.P) → (Fin p → MF.Q) → Matrix MF.T MF.T ℂ
  | 0, _, _ => 1
  | _ + 1, x, js => frameLeftRev (Fin.tail x) (Fin.tail js) * MF.frameLeft (x 0) (js 0)

/-- The forward product of the full-frame right merges of a block, line `0` first. -/
def frameRightFwd : ∀ {p : ℕ}, (Fin p → MF.P) → (Fin p → MF.Q) → Matrix MF.T MF.T ℂ
  | 0, _, _ => 1
  | _ + 1, x, js => MF.frameRight (x 0) (js 0) * frameRightFwd (Fin.tail x) (Fin.tail js)

/-- **The full-frame left merges of a block compress to the left merges.** -/
theorem iota_frameLeftRev : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q),
    MF.ιᴴ * MF.frameLeftRev x js = MF.leftRev x js * MF.ιᴴ
  | 0, x, js => by
    show MF.ιᴴ * 1 = 1 * MF.ιᴴ
    rw [Matrix.mul_one, Matrix.one_mul]
  | p + 1, x, js => by
    show MF.ιᴴ * (MF.frameLeftRev (Fin.tail x) (Fin.tail js) * MF.frameLeft (x 0) (js 0)) =
      MF.leftRev (Fin.tail x) (Fin.tail js) * MF.slotLeft (x 0) (js 0) * MF.ιᴴ
    rw [← Matrix.mul_assoc, iota_frameLeftRev (Fin.tail x) (Fin.tail js), Matrix.mul_assoc, MF.slotState_left,
      ← Matrix.mul_assoc]

/-- **The full-frame right merges of a block compress to the merges.** -/
theorem iota_frameRightFwd : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q),
    MF.ιᴴ * MF.frameRightFwd x js = MF.zFwd x js * MF.ιᴴ
  | 0, x, js => by
    show MF.ιᴴ * 1 = 1 * MF.ιᴴ
    rw [Matrix.mul_one, Matrix.one_mul]
  | p + 1, x, js => by
    show MF.ιᴴ * (MF.frameRight (x 0) (js 0) * MF.frameRightFwd (Fin.tail x) (Fin.tail js)) =
      MF.z (x 0) (js 0) * MF.zFwd (Fin.tail x) (Fin.tail js) * MF.ιᴴ
    rw [← Matrix.mul_assoc, MF.slotState_right, Matrix.mul_assoc, iota_frameRightFwd (Fin.tail x) (Fin.tail js),
      ← Matrix.mul_assoc]

end MergedFrame

end SymPlGH.Evaluation.Frames
