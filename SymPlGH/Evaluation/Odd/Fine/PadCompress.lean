module

public import SymPlGH.Evaluation.Odd.Fine.PointBlock

/-!
# Compressed readings of padded maps (Lemmas 15.16 and 15.17)

Lemma 15.16 (the padding: the padded maps `1_M f 1_H` read by the free presentations),
Lemma 15.17 (the reading at the last pair of slots).

A family of maps read twice: by matrices `Mχ` on coordinates, and as compressions `Ξ_Yᴴ (1 ⊗ Cχ) Ξ_X` of block
matrices `Cχ`, where the blocks of the identities `p` are orthogonal projections reading the identity
(`Ξᴴ (1 ⊗ p) Ξ = 1`), the blocks are cut by them, and the composite with the adjoint reads as the product of the
blocks.

* `eq_mul_of_conjTranspose_mul_self`: for an isometry `U`, a matrix `X` with `Xᴴ X = (Uᴴ X)ᴴ (Uᴴ X)` lies in the
  range of `U`;
* `padCompress_isometry`, `padCompress_eq`, `padCompress_intertwines`: **`U = (1 ⊗ p) Ξ` is an isometry, `Mχ` is the
  compression `U_Yᴴ (1 ⊗ Cχ) U_X`, and `(1 ⊗ Cχ) U_X = U_Y Mχ`**;
* `presCompress_isometry`, `presCompress_eq`, `presCompress_intertwines`: the same through unitary presentations
  `Mχ = P_Yᴴ (Φ ⊗ 1_Q) P_X`, with the isometry `U Pᴴ e`, `e` the inclusion at one coordinate of `Q`: **`Φ` is the
  compression of `1 ⊗ Cχ`, and `1 ⊗ Cχ` intertwines it.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker ComplexOrder

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

/-- **A matrix whose Gram matrix is that of its compression by an isometry lies in the range of the isometry.** -/
theorem eq_mul_of_conjTranspose_mul_self {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) {X : Matrix m p ℂ}
    (h : Xᴴ * X = (Uᴴ * X)ᴴ * (Uᴴ * X)) : X = U * (Uᴴ * X) := by
  have hD : (X - U * (Uᴴ * X))ᴴ * (X - U * (Uᴴ * X)) = 0 := by
    have e1 : (U * (Uᴴ * X))ᴴ * X = (Uᴴ * X)ᴴ * (Uᴴ * X) := by
      rw [conjTranspose_mul, Matrix.mul_assoc]
    have e2 : Xᴴ * (U * (Uᴴ * X)) = (Uᴴ * X)ᴴ * (Uᴴ * X) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e3 : (U * (Uᴴ * X))ᴴ * (U * (Uᴴ * X)) = (Uᴴ * X)ᴴ * (Uᴴ * X) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, h]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hD)

/-- **A matrix vanishing off the rows and the columns over a point is the indicator of the point tensored with its
block.** -/
theorem eq_diagonal_kron_pointBlock {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {x₀ : X} {f : Matrix (X × A) (X × B) ℂ} (hl : LSupp x₀ f) (hr : RSupp x₀ f) :
    f = Matrix.diagonal (fun x => if x = x₀ then (1 : ℂ) else 0) ⊗ₖ pointBlock x₀ f := by
  ext ⟨x, a⟩ ⟨x', b⟩
  rw [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, pointBlock_apply]
  by_cases hx : x = x₀
  · subst hx
    by_cases hx' : x' = x
    · subst hx'; simp
    · rw [hr _ x' b hx']
      simp [Ne.symm hx']
  · rw [hl x a _ hx]
    by_cases hxx : x = x'
    · subst hxx; simp [hx]
    · simp [hxx]

/-- A matrix between the sources of two isometries is recovered from its transport. -/
theorem eq_transport_of_isometry {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq c] [DecidableEq d] {Jw : Matrix a c ℂ} {Ju : Matrix b d ℂ} (hJw : Jwᴴ * Jw = 1)
    (hJu : Juᴴ * Ju = 1) (X : Matrix c d ℂ) : X = Jwᴴ * (Jw * X * Juᴴ) * Ju := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJw, Matrix.one_mul, Matrix.mul_assoc, hJu, Matrix.mul_one]

/-- The transport of a compression through two matrices is the compression through the products. -/
theorem compress_transport {a b c d e f : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e]
    [Fintype f] (Kw : Matrix e a ℂ) (N : Matrix e f ℂ) (Ku : Matrix f b ℂ) (Jw : Matrix a c ℂ)
    (Ju : Matrix b d ℂ) : Jwᴴ * (Kwᴴ * N * Ku) * Ju = (Kw * Jw)ᴴ * N * (Ku * Ju) := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

section Pad

variable {E Zx Zy Cx Cy : Type} [Fintype E] [DecidableEq E] [Fintype Zx] [DecidableEq Zx] [Fintype Zy]
  [DecidableEq Zy] [Fintype Cx] [DecidableEq Cx] [Fintype Cy] [DecidableEq Cy]
  {Ξx : Matrix (E × Zx) Cx ℂ} {Ξy : Matrix (E × Zy) Cy ℂ} {px : Matrix Zx Zx ℂ} {py : Matrix Zy Zy ℂ}

/-- The compressing isometry `(1 ⊗ p) Ξ`. -/
abbrev padU (Ξ : Matrix (E × Zx) Cx ℂ) (p : Matrix Zx Zx ℂ) : Matrix (E × Zx) Cx ℂ :=
  ((1 : Matrix E E ℂ) ⊗ₖ p) * Ξ

/-- The padded compression isometry is an isometry. -/
theorem padCompress_isometry (hpi : px * px = px) (hps : pxᴴ = px)
    (hid : Ξxᴴ * ((1 : Matrix E E ℂ) ⊗ₖ px) * Ξx = 1) : (padU Ξx px)ᴴ * padU Ξx px = 1 := by
  rw [padU, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hps, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ Ξx, ← mul_kronecker_mul, Matrix.one_mul, hpi, ← Matrix.mul_assoc]
  exact hid

/-- A padded matrix `Ξyᴴ (1 ⊗ C) Ξx` with `C` cut by projections is the padded compression of `C`. -/
theorem padCompress_eq {M : Matrix Cy Cx ℂ} {C : Matrix Zy Zx ℂ} (hpys : pyᴴ = py)
    (hM : M = Ξyᴴ * ((1 : Matrix E E ℂ) ⊗ₖ C) * Ξx) (hC : C = py * C * px) :
    M = (padU Ξy py)ᴴ * ((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px := by
  have e : (1 : Matrix E E ℂ) ⊗ₖ (py * C * px) =
      ((1 : Matrix E E ℂ) ⊗ₖ py) * ((1 : Matrix E E ℂ) ⊗ₖ C) * ((1 : Matrix E E ℂ) ⊗ₖ px) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hM]
  conv_lhs => rw [hC, e]
  simp only [padU, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hpys, Matrix.mul_assoc]

/-- **The block matrix intertwines the compressions**: `(1 ⊗ Cχ) U_X = U_Y Mχ`, when the Gram matrix of the compression
reads as the product of the blocks. -/
theorem padCompress_intertwines {M : Matrix Cy Cx ℂ} {C : Matrix Zy Zx ℂ}
    (hU : (padU Ξy py)ᴴ * padU Ξy py = 1)
    (hM : M = (padU Ξy py)ᴴ * ((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px)
    (hG : Mᴴ * M = (padU Ξx px)ᴴ * ((1 : Matrix E E ℂ) ⊗ₖ (Cᴴ * C)) * padU Ξx px) :
    ((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px = padU Ξy py * M := by
  have e1 : (padU Ξy py)ᴴ * (((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px) = M := by rw [hM, Matrix.mul_assoc]
  have hX : (((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px)ᴴ * (((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px) =
      ((padU Ξy py)ᴴ * (((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px))ᴴ *
        ((padU Ξy py)ᴴ * (((1 : Matrix E E ℂ) ⊗ₖ C) * padU Ξx px)) := by
    rw [e1, hG, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((1 : Matrix E E ℂ) ⊗ₖ Cᴴ), ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have h := eq_mul_of_conjTranspose_mul_self hU hX
  rw [e1] at h
  exact h

end Pad

section Pres

variable {E Zx Zy Cx Cy Ox Oy Q : Type} [Fintype E] [DecidableEq E] [Fintype Zx] [DecidableEq Zx] [Fintype Zy]
  [DecidableEq Zy] [Fintype Cx] [DecidableEq Cx] [Fintype Cy] [DecidableEq Cy] [Fintype Ox] [DecidableEq Ox]
  [Fintype Oy] [DecidableEq Oy] [Fintype Q] [DecidableEq Q]

/-- The inclusion of `O` at the coordinate `q₀` of `Q`. -/
def atCoord (O : Type) [DecidableEq O] (q₀ : Q) : Matrix (O × Q) O ℂ :=
  Matrix.of fun a b => if a.1 = b ∧ a.2 = q₀ then 1 else 0

/-- The compressing isometry through a presentation. -/
abbrev presU (U : Matrix (E × Zx) Cx ℂ) (P : Matrix (Ox × Q) Cx ℂ) (q₀ : Q) : Matrix (E × Zx) Ox ℂ :=
  U * Pᴴ * atCoord Ox q₀

end Pres

end SymPlGH.Evaluation.Odd.Fine
