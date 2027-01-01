module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Fine.ColInduce
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassRangeRead

/-!
# The tensor product over the reference of columns of openings (Lemma 13.19)

Lemma 13.19 (the right action of the reference on an opening `K ⊗ Y` is `cᴴ (1 ⊗ R) c` through the
passage `c`), Lemma 13.25 (the tensor rule of opened maps: the second factor is moved past the first by its passage).

For a Frobenius product `m` on `X`, a passage `c : Y₁ ⊗ X → X ⊗ Y₁` and columns `v` of `X ⊗ Y₁` and `u` of `X ⊗ Y₂`,
the **tensor product over the reference** `v ⊗_K u` is the column of `X ⊗ Y₁ ⊗ Y₂` obtained by letting each point `b`
of the reference in `u` act on `v` from the right through the passage: `v ⊗_K u = Σ_b (ρ_c(b) v) ⊗ u_b`, with
`ρ_c(b) = cᴴ (1 ⊗ R_b) c`.

* `lmulCol u`: the left multiplications of the points on `u`, `(a, z) ↦ L_a u_z`; `tensK_eq_ltensorMat`: the tensor
  product is the left tensor rule of `lmulCol u` applied to `v` beside the columns of `u`;
* `ltensorMat_mul_tensK`: **the left tensor rule of a left-linear `G` acts on the second factor**,
  `ltensorMat c G (v ⊗_K u) = v ⊗_K (G u)`, for a unitary passage;
* `rtensorMat_mul_tensK`: **the right tensor rule of a matrix `g` natural for the right actions through `c` and
  `c′` acts on the first factor**, `(g ⊗ 1) (v ⊗_K u) = (g v) ⊗_K′ u`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
  {W₁ W₁' W₂ W₂' Z₁ Z₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₁'] [DecidableEq W₁'] [Fintype W₂]
  [DecidableEq W₂] [Fintype W₂'] [DecidableEq W₂'] [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]

/-- The point `b` of the reference as a column. -/
def ptCol (b : X) : Matrix X Unit ℂ := Matrix.of fun i _ => if i = b then 1 else 0

/-- **The right action of the point `b` through a passage**: `ρ_c(b) = cᴴ (1 ⊗ R_b) c`. -/
def ptRight (c : Matrix (W₁ × X) (X × W₁) ℂ) (b : X) : Matrix (X × W₁) (X × W₁) ℂ :=
  cᴴ * ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ frobRight m (ptCol b)) * c

/-- The block of a column of `X ⊗ Y₂` at the point `b`. -/
def ptBlock (u : Matrix (X × W₂) Z₂ ℂ) (b : X) : Matrix W₂ Z₂ ℂ := Matrix.of fun w z => u (b, w) z

/-- **The tensor product over the reference of two columns of openings**: `v ⊗_K u = Σ_b (ρ_c(b) v) ⊗ u_b`. -/
def tensK (c : Matrix (W₁ × X) (X × W₁) ℂ) (v : Matrix (X × W₁) Z₁ ℂ) (u : Matrix (X × W₂) Z₂ ℂ) :
    Matrix (X × (W₁ × W₂)) (Z₁ × Z₂) ℂ :=
  ∑ b, ((ptRight m c b * v) ⊗ₖ ptBlock u b).submatrix (Equiv.prodAssoc X W₁ W₂).symm id

/-- **The left multiplications of the points on a column**: `(a, z) ↦ L_a u_z`. -/
def lmulCol (u : Matrix (X × W₂) Z₂ ℂ) : Matrix (X × W₂) (X × Z₂) ℂ :=
  ∑ b, frobRight m (ptCol b) ⊗ₖ ptBlock u b

/-- The column `v` beside the columns of `Z₂`. -/
def colBeside (Z : Type) [DecidableEq Z] (v : Matrix (X × W₁) Z₁ ℂ) : Matrix (X × (W₁ × Z)) (Z₁ × Z) ℂ :=
  Matrix.of fun i j => v (i.1, i.2.1) j.1 * (1 : Matrix Z Z ℂ) i.2.2 j.2

/-- The entry of the right multiplication by the point column `ptCol b` at `(i, j)` is `m i (j,
    b)`. -/
theorem frobRight_ptCol_apply (b i j : X) : frobRight m (ptCol b) i j = m i (j, b) := by
  simp [frobRight, ptCol]

/-- Entries of the left multiplication of a column family. -/
theorem lmulCol_apply (u : Matrix (X × W₂) Z₂ ℂ) (r : X) (w : W₂) (a : X) (z : Z₂) :
    lmulCol m u (r, w) (a, z) = ∑ b, m r (a, b) * u (b, w) z := by
  simp only [lmulCol, Matrix.sum_apply, kroneckerMap_apply, frobRight_ptCol_apply, ptBlock, Matrix.of_apply]

/-- `lmulCol u` at `(a, z)` is the left multiplication by `a` on the column `u_z`. -/
theorem lmulCol_apply_left (u : Matrix (X × W₂) Z₂ ℂ) (i : X × W₂) (a : X) (z : Z₂) :
    lmulCol m u i (a, z) = ((frobeniusLeftAction m (ptCol a) ⊗ₖ (1 : Matrix W₂ W₂ ℂ)) * u) i z := by
  obtain ⟨r, w⟩ := i
  rw [lmulCol_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [kroneckerMap_apply, Structure.frobeniusLeftAction_apply, ptCol]
  · intro w' _ hw
    simp [kroneckerMap_apply, Ne.symm hw]
  · simp

/-- **A left-linear matrix acting after the left multiplications of the points acts on the column.** -/
theorem mul_lmulCol {G : Matrix (X × W₂') (X × W₂) ℂ} (hG : LeftLin m G) (u : Matrix (X × W₂) Z₂ ℂ) :
    G * lmulCol m u = lmulCol m (G * u) := by
  ext i ⟨a, z⟩
  rw [lmulCol_apply_left, Matrix.mul_apply]
  have e : ∀ j, lmulCol m u j (a, z) = ((frobeniusLeftAction m (ptCol a) ⊗ₖ (1 : Matrix W₂ W₂ ℂ)) * u) j z :=
    fun j => lmulCol_apply_left m u j a z
  simp only [e]
  rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hG (ptCol a), Matrix.mul_assoc]

/-- The left tensor rule of a Kronecker product: the passage conjugate of the first factor, beside the second. -/
theorem ltensorMat_kronecker (c : Matrix (W₁ × X) (X × W₁) ℂ) (A : Matrix X X ℂ) (B : Matrix W₂ Z₂ ℂ) :
    ltensorMat c (A ⊗ₖ B) = ((cᴴ * ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ A) * c) ⊗ₖ B).submatrix
      (Equiv.prodAssoc X W₁ W₂).symm (Equiv.prodAssoc X W₁ Z₂).symm := by
  ext ⟨r, w, y⟩ ⟨r', w', z⟩
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.of_apply, kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, star_zero, apply_ite star]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a' _ => ?_
  by_cases h : t = a
  · subst h
    simp only [ite_true]
    rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
    simp only [ite_true]
    ring
  · simp [h]

/-- **The tensor product over the reference is the left tensor rule of `lmulCol u` applied to `v`.** -/
theorem tensK_eq_ltensorMat (c : Matrix (W₁ × X) (X × W₁) ℂ) (v : Matrix (X × W₁) Z₁ ℂ)
    (u : Matrix (X × W₂) Z₂ ℂ) :
    tensK m c v u = ltensorMat c (lmulCol m u) * colBeside Z₂ v := by
  have hk : (1 : Matrix W₁ W₁ ℂ) ⊗ₖ lmulCol m u =
      ∑ b, (1 : Matrix W₁ W₁ ℂ) ⊗ₖ (frobRight m (ptCol b) ⊗ₖ ptBlock u b) := by
    ext i j
    simp only [lmulCol, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hl : ltensorMat c (lmulCol m u) = ∑ b, ltensorMat c (frobRight m (ptCol b) ⊗ₖ ptBlock u b) := by
    unfold ltensorMat
    rw [hk, Matrix.mul_sum, Matrix.sum_mul]
  rw [hl, Matrix.sum_mul]
  unfold tensK
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ltensorMat_kronecker]
  ext ⟨r, w, y⟩ ⟨z₁, z₂⟩
  simp only [ptRight, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, kroneckerMap_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, colBeside, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w' _ => ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The passage beside a word is a coisometry when the passage is. -/
theorem passInMat_mul_conjTranspose {c : Matrix (W₁ × X) (X × W₁) ℂ} (hc : c * cᴴ = 1) (Y : Type) [Fintype Y]
    [DecidableEq Y] : passInMat c Y * (passInMat c Y)ᴴ = 1 := by
  rw [passInMat_eq_kronecker, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The left tensor rule is multiplicative** for a coisometric passage. -/
theorem ltensorMat_mul_ltensorMat {c : Matrix (W₁ × X) (X × W₁) ℂ} (hc : c * cᴴ = 1)
    {Y Y' Y'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Y''] [DecidableEq Y'']
    (G : Matrix (X × Y'') (X × Y') ℂ) (H : Matrix (X × Y') (X × Y) ℂ) :
    ltensorMat c G * ltensorMat c H = ltensorMat c (G * H) := by
  unfold ltensorMat
  have e := passInMat_mul_conjTranspose hc Y'
  calc (passInMat c Y'')ᴴ * ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ G) * passInMat c Y' *
        ((passInMat c Y')ᴴ * ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ H) * passInMat c Y)
      = (passInMat c Y'')ᴴ * ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ G) * (passInMat c Y' * (passInMat c Y')ᴴ) *
          ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ H) * passInMat c Y := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e, Matrix.mul_one, Matrix.mul_assoc _ ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ G), ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]

/-- **The left tensor rule of a left-linear matrix acts on the second factor** of a tensor product over the
reference: `ltensorMat c G (v ⊗_K u) = v ⊗_K (G u)`. -/
theorem ltensorMat_mul_tensK {c : Matrix (W₁ × X) (X × W₁) ℂ} (hc : c * cᴴ = 1) {G : Matrix (X × W₂') (X × W₂) ℂ}
    (hG : LeftLin m G) (v : Matrix (X × W₁) Z₁ ℂ) (u : Matrix (X × W₂) Z₂ ℂ) :
    ltensorMat c G * tensK m c v u = tensK m c v (G * u) := by
  rw [tensK_eq_ltensorMat, tensK_eq_ltensorMat, ← Matrix.mul_assoc, ltensorMat_mul_ltensorMat hc,
    mul_lmulCol m hG]

/-- The right tensor rule on a column beside a block. -/
theorem rtensorMat_mul_kronecker_assoc (g : Matrix (X × W₁') (X × W₁) ℂ) (M : Matrix (X × W₁) Z₁ ℂ)
    (B : Matrix W₂ Z₂ ℂ) :
    rtensorMat g W₂ * (M ⊗ₖ B).submatrix (Equiv.prodAssoc X W₁ W₂).symm id =
      ((g * M) ⊗ₖ B).submatrix (Equiv.prodAssoc X W₁' W₂).symm id := by
  ext ⟨r, w, y⟩ ⟨z₁, z₂⟩
  simp only [rtensorMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, id, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w' _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The right tensor rule of a matrix natural for the right actions acts on the first factor** of a tensor
product over the reference: `(g ⊗ 1) (v ⊗_K u) = (g v) ⊗_K′ u`, when `g ρ_c(b) = ρ_c′(b) g` for every point `b`. -/
theorem rtensorMat_mul_tensK (c : Matrix (W₁ × X) (X × W₁) ℂ) (c' : Matrix (W₁' × X) (X × W₁') ℂ)
    {g : Matrix (X × W₁') (X × W₁) ℂ} (hg : ∀ b, g * ptRight m c b = ptRight m c' b * g)
    (v : Matrix (X × W₁) Z₁ ℂ) (u : Matrix (X × W₂) Z₂ ℂ) :
    rtensorMat g W₂ * tensK m c v u = tensK m c' (g * v) u := by
  unfold tensK
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rtensorMat_mul_kronecker_assoc, ← Matrix.mul_assoc, hg b, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
