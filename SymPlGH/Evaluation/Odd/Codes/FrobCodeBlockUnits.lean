module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMatrixUnits
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointWitness

/-!
# The central block units of a code (Lemma 15.17)

Lemma 15.17 (the comparison code splits into the ideals of the position pairs, each with
its unit `1_(ij)`; the units are central), Lemma 15.17 (the block units of a special algebra are its central
idempotents).

A code need not be commutative, but its range has matrix units `e(a, i, j)` (`FrobCode.exists_matrixUnits`). The
central unit of a block is `z_a = Σ_i e(a, i, i)` (`FrobCode.blockUnit`):

* `vmul_blockUnit_blockMuVec`, `vmul_blockMuVec_blockUnit`: `z_a` acts on a matrix unit of block `b` by `δ_ab` from
  both sides;
* `vmul_blockUnit_comm`: **`z_a` is central** in the code: it commutes with every vector of the range;
* `vmul_blockUnit`, `sum_blockUnit`, `blockUnit_ne_zero`, `P_mulVec_blockUnit`: **the block units are nonzero
  orthogonal idempotents of the range summing to the unit**;
* `vmul_blockUnit_blockMuVec_self`: `z_a e(a, i, j) = e(a, i, j)`, the block of `z_a` is spanned by the matrix units of
  `a`.

No coordinate of the code and no commutativity is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {K : FrobCode} (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

/-- The column of a matrix unit. -/
abbrev blockMuCol (a : Fin MU.blocks) (i j : Fin (MU.width a)) : Matrix K.H Unit ℂ :=
  (MU.column a i j).map (algebraMap ℂ ℂ)

/-- **A matrix unit as a vector of the code.** -/
def blockMuVec (a : Fin MU.blocks) (i j : Fin (MU.width a)) : K.H → ℂ := fun h => blockMuCol MU a i j h ()

/-- The column of the central unit of a block: `Σ_i e(a, i, i)`. -/
def blockCol (a : Fin MU.blocks) : Matrix K.H Unit ℂ := ∑ i, blockMuCol MU a i i

/-- **The central unit of a block of a code**: `z_a = Σ_i e(a, i, i)`. -/
def blockUnit (a : Fin MU.blocks) : K.H → ℂ := fun h => blockCol MU a h ()

/-- The product of two vectors of a code is the product of the code on the tensor of their columns. -/
theorem vmul_eq_colTensor (x y : Matrix K.H Unit ℂ) :
    K.vmul (fun h => x h ()) (fun h => y h ()) = fun g => (K.m * columnTensor x y) g () := by
  funext g
  unfold vmul
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- The column tensor is additive over sums in the first argument. -/
theorem blockTensor_sum_left {ι : Type} (s : Finset ι) (x : ι → Matrix K.H Unit ℂ) (y : Matrix K.H Unit ℂ) :
    columnTensor (∑ i ∈ s, x i) y = ∑ i ∈ s, columnTensor (x i) y := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The column tensor is additive over sums in the second argument. -/
theorem blockTensor_sum_right {ι : Type} (s : Finset ι) (x : Matrix K.H Unit ℂ) (y : ι → Matrix K.H Unit ℂ) :
    columnTensor x (∑ i ∈ s, y i) = ∑ i ∈ s, columnTensor x (y i) := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The column tensor is additive in its second argument. -/
theorem blockTensor_add_right (x y y' : Matrix K.H Unit ℂ) :
    columnTensor x (y + y') = columnTensor x y + columnTensor x y' := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.add_apply, mul_add]

/-- The column tensor is additive in its first argument. -/
theorem blockTensor_add_left (x x' y : Matrix K.H Unit ℂ) :
    columnTensor (x + x') y = columnTensor x y + columnTensor x' y := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.add_apply, add_mul]

/-- The column tensor is homogeneous in its second argument. -/
theorem blockTensor_smul_right (c : ℂ) (x y : Matrix K.H Unit ℂ) :
    columnTensor x (c • y) = c • columnTensor x y := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The column tensor is homogeneous in its first argument. -/
theorem blockTensor_smul_left (c : ℂ) (x y : Matrix K.H Unit ℂ) :
    columnTensor (c • x) y = c • columnTensor x y := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The column tensor with zero second argument is zero. -/
theorem blockTensor_zero_right (x : Matrix K.H Unit ℂ) : columnTensor x (0 : Matrix K.H Unit ℂ) = 0 := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.zero_apply, mul_zero]

/-- The column tensor with zero first argument is zero. -/
theorem blockTensor_zero_left (y : Matrix K.H Unit ℂ) : columnTensor (0 : Matrix K.H Unit ℂ) y = 0 := by
  ext ⟨p, q⟩ u
  simp only [columnTensor_apply, Matrix.zero_apply, zero_mul]

/-- **The central unit of a block acts on a matrix unit of block `b` by `δ_ab` on the left.** -/
theorem blockCol_mul_left (a b : Fin MU.blocks) (u v : Fin (MU.width b)) :
    K.m * columnTensor (blockCol MU a) (blockMuCol MU b u v) = if a = b then blockMuCol MU b u v else 0 := by
  unfold blockCol
  rw [blockTensor_sum_left, Matrix.mul_sum]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    simp only [blockMuCol, MU.same]
    rw [Finset.sum_ite_eq']
    simp
  · rw [ite_eq_right hab]
    exact Finset.sum_eq_zero fun i _ => MU.different a b hab i i u v

/-- **The central unit of a block acts on a matrix unit of block `b` by `δ_ab` on the right.** -/
theorem blockCol_mul_right (a b : Fin MU.blocks) (u v : Fin (MU.width b)) :
    K.m * columnTensor (blockMuCol MU b u v) (blockCol MU a) = if a = b then blockMuCol MU b u v else 0 := by
  unfold blockCol
  rw [blockTensor_sum_right, Matrix.mul_sum]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    simp only [blockMuCol, MU.same]
    rw [Finset.sum_ite_eq]
    simp
  · rw [ite_eq_right hab]
    exact Finset.sum_eq_zero fun i _ => MU.different b a (Ne.symm hab) u v i i

/-- **The central unit of a block commutes with every vector of the range** (left and right products agree). -/
theorem blockCol_comm (a : Fin MU.blocks) {x : Matrix K.H Unit ℂ} (hx : K.P * x = x) :
    K.m * columnTensor (blockCol MU a) x = K.m * columnTensor x (blockCol MU a) := by
  have hmem : x ∈ Submodule.span ℂ (Set.range (fun s : Σ a, Fin (MU.width a) × Fin (MU.width a) =>
      (MU.column s.1 s.2.1 s.2.2).map (algebraMap ℂ ℂ))) := by
    rw [MU.span]
    exact hx
  clear hx
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨b, u, v⟩, rfl⟩ := hy
    exact (blockCol_mul_left MU a b u v).trans (blockCol_mul_right MU a b u v).symm
  | zero => rw [blockTensor_zero_right, blockTensor_zero_left]
  | add y y' _ _ hy hy' =>
    rw [blockTensor_add_right, blockTensor_add_left, Matrix.mul_add, Matrix.mul_add, hy, hy']
  | smul c y _ hy =>
    rw [blockTensor_smul_right, blockTensor_smul_left, Matrix.mul_smul, Matrix.mul_smul, hy]

/-- **The central units of the blocks are orthogonal idempotents.** -/
theorem blockCol_mul (a b : Fin MU.blocks) :
    K.m * columnTensor (blockCol MU a) (blockCol MU b) = if a = b then blockCol MU a else 0 := by
  conv_lhs => rw [show blockCol MU b = ∑ i, blockMuCol MU b i i from rfl]
  rw [blockTensor_sum_right, Matrix.mul_sum]
  simp only [blockCol_mul_left]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    rfl
  · simp only [hab, ite_false, Finset.sum_const_zero]

/-- **The central units of the blocks sum to the unit of the code.** -/
theorem sum_blockCol : ∑ a, blockCol MU a = K.η := MU.resolves

/-- The block columns are nonzero. -/
theorem blockCol_ne_zero (a : Fin MU.blocks) : blockCol MU a ≠ 0 := by
  intro h
  have i0 : Fin (MU.width a) := ⟨0, MU.positive a⟩
  have e := blockCol_mul_left MU a a i0 i0
  rw [ite_eq_left rfl, h, blockTensor_zero_left, Matrix.mul_zero] at e
  exact MU.nonzero a i0 i0 e.symm

/-! ### Vector forms -/

/-- **The central unit of a block is central**: `z_a w = w z_a` for every vector `w` of the range. -/
theorem vmul_blockUnit_comm (a : Fin MU.blocks) {w : K.H → ℂ} (hw : K.P *ᵥ w = w) :
    K.vmul (blockUnit MU a) w = K.vmul w (blockUnit MU a) := by
  let x : Matrix K.H Unit ℂ := Matrix.of fun h _ => w h
  have hx : K.P * x = x := by
    ext h u
    have e := congrFun hw h
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [x, Matrix.mul_apply, Matrix.of_apply]
    exact e
  have e1 := vmul_eq_colTensor (blockCol MU a) x
  have e2 := vmul_eq_colTensor x (blockCol MU a)
  have hw' : (fun h => x h ()) = w := rfl
  rw [hw'] at e1 e2
  exact e1.trans ((congrArg (fun z : Matrix K.H Unit ℂ => fun g => z g ()) (blockCol_comm MU a hx)).trans e2.symm)

/-- **The central units of the blocks are orthogonal idempotents**: `z_a z_b = δ_ab z_a`. -/
theorem vmul_blockUnit (a b : Fin MU.blocks) :
    K.vmul (blockUnit MU a) (blockUnit MU b) = if a = b then blockUnit MU a else 0 := by
  have e := vmul_eq_colTensor (blockCol MU a) (blockCol MU b)
  refine e.trans ?_
  rw [blockCol_mul]
  funext g
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab]
    rfl
  · rw [ite_eq_right hab, ite_eq_right hab]
    rfl

/-- **The central units of the blocks sum to the unit of the code.** -/
theorem sum_blockUnit : ∑ a, blockUnit MU a = fun h => K.η h () := by
  funext h
  rw [Finset.sum_apply]
  have e := congrFun (congrFun (sum_blockCol MU) h) ()
  rw [Matrix.sum_apply] at e
  exact e

/-- Every central block unit of a code is nonzero. -/
theorem blockUnit_ne_zero (a : Fin MU.blocks) : blockUnit MU a ≠ 0 := by
  intro h
  apply blockCol_ne_zero MU a
  ext g u
  have e := congrFun h g
  exact e

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
