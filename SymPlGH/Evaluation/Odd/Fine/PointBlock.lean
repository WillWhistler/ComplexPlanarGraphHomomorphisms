module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Frames.CarrierRightUnit

/-!
# The block of a matrix over one point of the reference (Section 15)

Section 15 (the host at `e` is the cut opening of `C_0` over `eK⁺`, with `e = l p` the image of
the copied points; the reading at the last pair of slots, on `K ⊗ Y` with `K` the frame of
the last two slots), Section 13 (the multiplication by a point indicator is a central projection).

A matrix on `K ⊗ Y`, `K` a finite set of points, has at a point `x₀` the block of its entries over `x₀`
(`pointBlock`). The block of a product is the product of the blocks when the first factor takes the coordinates over
`x₀` only to coordinates over `x₀` (`RowCut`), or when the second factor reaches the coordinates over `x₀` only from
coordinates over `x₀` (`ColCut`). A matrix vanishing off the columns, or off the rows, over `x₀` (`RSupp`, `LSupp`)
has the first, or the second, property; so has every Kronecker product `1 ⊗ M` both.

* the right tensor rule has the block `pointBlock g ⊗ 1` (`pointBlock_rtensorMat`);
* the left tensor rule through a passage `c`, for `g` vanishing off the coordinates over `x₀` on both sides, has the
  block `(uᴴ u) ⊗ pointBlock g`, with `u` the block of the passage at `(x₀, x₀)` (`pointBlock_ltensorMat`); no
  property of `c` is used;
* a matrix fixed by the point indicator `D = diag(1_{x₀})` on the right, or on the left, vanishes off the columns, or
  the rows, over `x₀` (`RSupp.of_eq_mul`, `LSupp.of_eq_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] (x₀ : X)
  {A B E Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype Z] [DecidableEq Z]

/-- **The block of a matrix over a point** `x₀` of the reference: its entries between the coordinates over `x₀`. -/
def pointBlock (f : Matrix (X × A) (X × B) ℂ) : Matrix A B ℂ :=
  Matrix.of fun a b => f (x₀, a) (x₀, b)

/-- The entry of the point block of `f` at `x₀` at `(a, b)` is `f (x₀, a) (x₀, b)`. -/
theorem pointBlock_apply (f : Matrix (X × A) (X × B) ℂ) (a : A) (b : B) :
    pointBlock x₀ f a b = f (x₀, a) (x₀, b) := rfl

/-- The coordinates over `x₀` are taken only to coordinates over `x₀`. -/
def RowCut (f : Matrix (X × A) (X × B) ℂ) : Prop :=
  ∀ a x b, x ≠ x₀ → f (x₀, a) (x, b) = 0

/-- The coordinates over `x₀` are reached only from coordinates over `x₀`. -/
def ColCut (f : Matrix (X × A) (X × B) ℂ) : Prop :=
  ∀ x a b, x ≠ x₀ → f (x, a) (x₀, b) = 0

/-- The matrix vanishes off the columns over `x₀`. -/
def RSupp (f : Matrix (X × A) (X × B) ℂ) : Prop :=
  ∀ i x b, x ≠ x₀ → f i (x, b) = 0

/-- The matrix vanishes off the rows over `x₀`. -/
def LSupp (f : Matrix (X × A) (X × B) ℂ) : Prop :=
  ∀ x a j, x ≠ x₀ → f (x, a) j = 0

/-- The indicator of the point `x₀` on `K ⊗ Y`. -/
abbrev pointProj (A : Type) [DecidableEq A] : Matrix (X × A) (X × A) ℂ :=
  Matrix.diagonal (fun x => if x = x₀ then (1 : ℂ) else 0) ⊗ₖ (1 : Matrix A A ℂ)

variable {x₀}

/-- A matrix right-supported at `x₀` is row-cut at `x₀`. -/
theorem RSupp.row_cut {f : Matrix (X × A) (X × B) ℂ} (h : RSupp x₀ f) : RowCut x₀ f :=
  fun _ x b hx => h _ x b hx

/-- A matrix left-supported at `x₀` is column-cut at `x₀`. -/
theorem LSupp.colCut {f : Matrix (X × A) (X × B) ℂ} (h : LSupp x₀ f) : ColCut x₀ f :=
  fun x a _ hx => h x a _ hx

/-! ### Products -/

/-- **The block of a product is the product of the blocks** when the first factor takes the coordinates over the
point only to coordinates over the point. -/
theorem pointBlock_mul_of_rowCut {f : Matrix (X × A) (X × B) ℂ} (hf : RowCut x₀ f) (g : Matrix (X × B) (X × E) ℂ) :
    pointBlock x₀ (f * g) = pointBlock x₀ f * pointBlock x₀ g := by
  ext a e
  simp only [pointBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀ (fun x _ hx => Finset.sum_eq_zero fun b _ => by rw [hf a x b hx, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]

/-- **The block of a product is the product of the blocks** when the second factor reaches the coordinates over the
point only from coordinates over the point. -/
theorem pointBlock_mul_of_colCut (f : Matrix (X × A) (X × B) ℂ) {g : Matrix (X × B) (X × E) ℂ} (hg : ColCut x₀ g) :
    pointBlock x₀ (f * g) = pointBlock x₀ f * pointBlock x₀ g := by
  ext a e
  simp only [pointBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀ (fun x _ hx => Finset.sum_eq_zero fun b _ => by rw [hg x b e hx, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

/-- Row-cut matrices are closed under products. -/
theorem RowCut.mul {f : Matrix (X × A) (X × B) ℂ} {g : Matrix (X × B) (X × E) ℂ} (hf : RowCut x₀ f)
    (hg : RowCut x₀ g) : RowCut x₀ (f * g) := by
  intro a x e hx
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hy : y = x₀
  · subst hy
    rw [hg b x e hx, mul_zero]
  · rw [hf a y b hy, zero_mul]

/-- Column-cut matrices are closed under products. -/
theorem ColCut.mul {f : Matrix (X × A) (X × B) ℂ} {g : Matrix (X × B) (X × E) ℂ} (hf : ColCut x₀ f)
    (hg : ColCut x₀ g) : ColCut x₀ (f * g) := by
  intro x a e hx
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hy : y = x₀
  · subst hy
    rw [hf x a b hx, zero_mul]
  · rw [hg y b e hy, mul_zero]

/-- Right support at `x₀` is preserved by left multiplication. -/
theorem RSupp.mul_left (f : Matrix (X × A) (X × B) ℂ) {g : Matrix (X × B) (X × E) ℂ} (hg : RSupp x₀ g) :
    RSupp x₀ (f * g) := by
  intro i x e hx
  simp only [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [hg j x e hx, mul_zero]

/-- Left support at `x₀` is preserved by right multiplication. -/
theorem LSupp.mul_right {f : Matrix (X × A) (X × B) ℂ} (hf : LSupp x₀ f) (g : Matrix (X × B) (X × E) ℂ) :
    LSupp x₀ (f * g) := by
  intro x a j hx
  simp only [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hf x a i hx, zero_mul]

/-! ### Adjoints and scalars -/

/-- The point block of an adjoint is the adjoint point block. -/
theorem pointBlock_conjTranspose (f : Matrix (X × A) (X × B) ℂ) : pointBlock x₀ fᴴ = (pointBlock x₀ f)ᴴ := by
  ext b a
  rfl

/-- The adjoint of a right-supported matrix is left-supported. -/
theorem RSupp.conjTranspose {f : Matrix (X × A) (X × B) ℂ} (h : RSupp x₀ f) : LSupp x₀ fᴴ := by
  intro x b j hx
  rw [Matrix.conjTranspose_apply, h j x b hx, star_zero]

/-- The adjoint of a left-supported matrix is right-supported. -/
theorem LSupp.conjTranspose {f : Matrix (X × A) (X × B) ℂ} (h : LSupp x₀ f) : RSupp x₀ fᴴ := by
  intro i x a hx
  rw [Matrix.conjTranspose_apply, h x a i hx, star_zero]

/-- The adjoint of a row-cut matrix is column-cut. -/
theorem RowCut.conjTranspose {f : Matrix (X × A) (X × B) ℂ} (h : RowCut x₀ f) : ColCut x₀ fᴴ := by
  intro x b a hx
  rw [Matrix.conjTranspose_apply, h a x b hx, star_zero]

/-- The adjoint of a column-cut matrix is row-cut. -/
theorem ColCut.conjTranspose {f : Matrix (X × A) (X × B) ℂ} (h : ColCut x₀ f) : RowCut x₀ fᴴ := by
  intro b x a hx
  rw [Matrix.conjTranspose_apply, h x a b hx, star_zero]

/-- The point block is homogeneous. -/
theorem pointBlock_smul (c : ℂ) (f : Matrix (X × A) (X × B) ℂ) : pointBlock x₀ (c • f) = c • pointBlock x₀ f := by
  ext a b
  rfl

/-- Right support is preserved by scalars. -/
theorem RSupp.smul {f : Matrix (X × A) (X × B) ℂ} (h : RSupp x₀ f) (c : ℂ) : RSupp x₀ (c • f) := by
  intro i x b hx
  rw [Matrix.smul_apply, h i x b hx, smul_zero]

/-- Left support is preserved by scalars. -/
theorem LSupp.smul {f : Matrix (X × A) (X × B) ℂ} (h : LSupp x₀ f) (c : ℂ) : LSupp x₀ (c • f) := by
  intro x a j hx
  rw [Matrix.smul_apply, h x a j hx, smul_zero]

/-! ### Kronecker products with the identity of the reference -/

/-- The block at a point of the identity tensored with `M` is `M`. -/
theorem pointBlock_one_kron (M : Matrix A B ℂ) : pointBlock x₀ ((1 : Matrix X X ℂ) ⊗ₖ M) = M := by
  ext a b
  simp [pointBlock, Matrix.kroneckerMap_apply]

/-- Matrices `1 ⊗ₖ M` are row-cut. -/
theorem rowCut_one_kron (M : Matrix A B ℂ) : RowCut x₀ ((1 : Matrix X X ℂ) ⊗ₖ M) := by
  intro a x b hx
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx), zero_mul]

/-- Matrices `1 ⊗ₖ M` are column-cut. -/
theorem colCut_one_kron (M : Matrix A B ℂ) : ColCut x₀ ((1 : Matrix X X ℂ) ⊗ₖ M) := by
  intro x a b hx
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx, zero_mul]

/-- The point block of `(1 ⊗ₖ M) f` is `M` times the point block of `f`. -/
theorem pointBlock_one_kron_mul (M : Matrix A B ℂ) (f : Matrix (X × B) (X × E) ℂ) :
    pointBlock x₀ (((1 : Matrix X X ℂ) ⊗ₖ M) * f) = M * pointBlock x₀ f := by
  rw [pointBlock_mul_of_rowCut (rowCut_one_kron M), pointBlock_one_kron]

/-- The point block of `f (1 ⊗ₖ M)` is the point block of `f` times `M`. -/
theorem pointBlock_mul_one_kron (f : Matrix (X × A) (X × B) ℂ) (M : Matrix B E ℂ) :
    pointBlock x₀ (f * ((1 : Matrix X X ℂ) ⊗ₖ M)) = pointBlock x₀ f * M := by
  rw [pointBlock_mul_of_colCut f (colCut_one_kron M), pointBlock_one_kron]

/-- A matrix vanishing off the columns over the point still does after a Kronecker product `1 ⊗ M`. -/
theorem RSupp.mul_one_kron {f : Matrix (X × A) (X × B) ℂ} (h : RSupp x₀ f) (M : Matrix B E ℂ) :
    RSupp x₀ (f * ((1 : Matrix X X ℂ) ⊗ₖ M)) := by
  intro i x e hx
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hy : y = x
  · subst hy
    rw [h i y b hx, zero_mul]
  · rw [Matrix.one_apply_ne hy, zero_mul, mul_zero]

/-- A matrix vanishing off the rows over the point still does before a Kronecker product `1 ⊗ M`. -/
theorem LSupp.one_kron_mul {f : Matrix (X × B) (X × E) ℂ} (h : LSupp x₀ f) (M : Matrix A B ℂ) :
    LSupp x₀ (((1 : Matrix X X ℂ) ⊗ₖ M) * f) := by
  intro x a j hx
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hy : x = y
  · subst hy
    rw [h x b j hx, mul_zero]
  · rw [Matrix.one_apply_ne hy, zero_mul, zero_mul]

/-- The right unitor conjugates `N ⊗ 1_ℂ` back to `N`. -/
theorem rightUnitorMat_kron_one (N : Matrix A A ℂ) :
    Frames.CodeFamily.Carrier.rightUnitorMat A * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (Frames.CodeFamily.Carrier.rightUnitorMat A)ᴴ = N := by
  ext a a'
  simp [Frames.CodeFamily.Carrier.rightUnitorMat, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply]

/-! ### The point indicator -/

/-- The point projection is left-supported. -/
theorem lSupp_pointProj : LSupp x₀ (pointProj x₀ A) := by
  intro x a j hx
  simp [pointProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hx]

/-- The point projection is right-supported. -/
theorem rSupp_pointProj : RSupp x₀ (pointProj x₀ A) := by
  intro i x a hx
  by_cases h : i.1 = x
  · obtain ⟨i1, i2⟩ := i
    subst h
    simp [pointProj, Matrix.kroneckerMap_apply, hx]
  · simp [pointProj, Matrix.kroneckerMap_apply, h]

/-- The point block of the point projection is the identity. -/
theorem pointBlock_pointProj : pointBlock x₀ (pointProj x₀ A) = 1 := by
  ext a b
  simp [pointBlock, Matrix.kroneckerMap_apply]

/-! ### The tensor rules -/

/-- **The block of the right tensor rule** is the block tensored with the identity. -/
theorem pointBlock_rtensorMat (g : Matrix (X × A) (X × B) ℂ) :
    pointBlock x₀ (rtensorMat g Z) = pointBlock x₀ g ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext ⟨a, z⟩ ⟨b, z'⟩
  simp [pointBlock, rtensorMat, Matrix.kroneckerMap_apply]

/-- Right support is preserved by the right tensor. -/
theorem RSupp.rtensorMat {g : Matrix (X × A) (X × B) ℂ} (h : RSupp x₀ g) : RSupp x₀ (rtensorMat g Z) := by
  intro i x b hx
  simp only [Fine.rtensorMat, Matrix.of_apply]
  rw [h _ x b.1 hx, zero_mul]

/-- Left support is preserved by the right tensor. -/
theorem LSupp.rtensorMat {g : Matrix (X × A) (X × B) ℂ} (h : LSupp x₀ g) : LSupp x₀ (rtensorMat g Z) := by
  intro x a j hx
  simp only [Fine.rtensorMat, Matrix.of_apply]
  rw [h x a.1 _ hx, zero_mul]

/-- **The block of the left tensor rule through a passage** `c`, for a matrix vanishing off the coordinates over the
point on both sides: the block of `c` at the point twice, `uᴴ u`, tensored with the block. -/
theorem pointBlock_ltensorMat (c : Matrix (Z × X) (X × Z) ℂ) {g : Matrix (X × A) (X × B) ℂ} (hl : LSupp x₀ g)
    (hr : RSupp x₀ g) :
    pointBlock x₀ (ltensorMat c g) = ((passageBlock c x₀ x₀)ᴴ * passageBlock c x₀ x₀) ⊗ₖ pointBlock x₀ g := by
  ext ⟨z, a⟩ ⟨z', b⟩
  rw [pointBlock_apply, ltensorMat_apply, Matrix.kroneckerMap_apply, pointBlock_apply]
  rw [Finset.sum_eq_single x₀ (fun τ _ h => Finset.sum_eq_zero fun τ' _ => by rw [hl τ a _ h, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single x₀ (fun τ' _ h => by rw [hr _ τ' b h, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  ring

/-- **The block over a point of the left tensor rule of a closed arrow moved by the right unitor**, for a closed arrow
vanishing off the coordinates over the point with the block `1` there: `uᴴ u`, `u` the block of the passage. -/
theorem pointBlock_rightUnitor_ltensorMat (T : Matrix (Z × X) (X × Z) ℂ) {Q : Matrix (X × Unit) (X × Unit) ℂ}
    (hl : LSupp x₀ Q) (hr : RSupp x₀ Q) (hb : pointBlock x₀ Q = 1) :
    pointBlock x₀ (((1 : Matrix X X ℂ) ⊗ₖ Frames.CodeFamily.Carrier.rightUnitorMat Z) * ltensorMat T Q *
      ((1 : Matrix X X ℂ) ⊗ₖ Frames.CodeFamily.Carrier.rightUnitorMat Z)ᴴ) =
      (passageBlock T x₀ x₀)ᴴ * passageBlock T x₀ x₀ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pointBlock_mul_one_kron, pointBlock_one_kron_mul,
    pointBlock_ltensorMat T hl hr, hb, rightUnitorMat_kron_one]

end SymPlGH.Evaluation.Odd.Fine
