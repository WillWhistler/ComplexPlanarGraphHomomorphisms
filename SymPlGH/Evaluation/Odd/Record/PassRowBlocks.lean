module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# Rows of intertwined passages in blocks (Lemma 15.17)

Lemma 15.17 (a passage keeping the range of a code reads as the passage of the code on its
range), Lemma 15.17 (the first position map natural for the code passages).

* `pass_mul_emb_of_keep`: a passage keeping the range of an isometry `E` intertwines `E` with its compression;
* `codeBlock_row_of_intertwine`: `T (E ⊗ 1) = (1 ⊗ E) S` read in blocks along a row of `T`;
* `passNatural_codeBlock`: a matrix natural from `S_Z` to `S_J` carries the blocks,
  `Σ_ℓ f(h, ℓ) S_Z(ℓ, z) = Σ_y f(y, z) S_J(h, y)` (the square of `plain_of_factor`);
* `gram_passNatural`, `gram_codeBlock`: for `f` natural from `S_Z` to `S_J` with its adjoint natural back and a
  natural `V Vᴴ`, the Gram matrix `(f V)(f V)ᴴ` commutes with the blocks of `S_J`; with `V = 1` this is the Gram
  `f fᴴ` of the whole code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open ComplexRecordData (codeBlock)
open scoped Kronecker

variable {Y X H : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

/-- **A passage keeping the range of an isometry intertwines it with its compression**: from
`T (E Eᴴ ⊗ 1) = (1 ⊗ E Eᴴ) T` and `Eᴴ E = 1`, `T (E ⊗ 1) = (1 ⊗ E) ((1 ⊗ E)ᴴ T (E ⊗ 1))`. -/
theorem pass_mul_emb_of_keep (T : Matrix (Y × X) (X × Y) ℂ) (E : Matrix X H ℂ) (hiso : Eᴴ * E = 1)
    (hkeep : T * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Eᴴ)) * T) :
    T * (E ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ E) * (((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ * T * (E ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have e1 : E ⊗ₖ (1 : Matrix Y Y ℂ) = ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hiso, Matrix.mul_one, Matrix.mul_one]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ E) * ((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ (E * Eᴴ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc T * (E ⊗ₖ (1 : Matrix Y Y ℂ))
      = T * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [Matrix.mul_assoc, ← e1]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * ((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ * T * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hkeep, e2]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **A row of an intertwiner in blocks**: from `T (E ⊗ 1) = (1 ⊗ E) S`, the row `x` of the blocks of `T` against
the column `z` of `E` is the row `x` of `E` against the blocks of `S` at `z`:
`Σ_w E(w, z) T_(x w) = Σ_k E(x, k) S_(k z)`. -/
theorem codeBlock_row_of_intertwine (T : Matrix (Y × X) (X × Y) ℂ) (E : Matrix X H ℂ)
    (S : Matrix (Y × H) (H × Y) ℂ) (h : T * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * S) (x : X)
    (z : H) : ∑ w, E w z • codeBlock T x w = ∑ k, E x k • codeBlock S k z := by
  ext y y'
  have hy := congrFun (congrFun h (y, x)) (z, y')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hy
  rw [Finset.sum_comm] at hy
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hy
  simp only [Matrix.sum_apply, Matrix.smul_apply, codeBlock, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun w _ => mul_comm (E w z) (T (y, x) (w, y'))]
  exact hy

/-- **A row of a passage keeping the range of an isometry, against its compression**: from
`T (E Eᴴ ⊗ 1) = (1 ⊗ E Eᴴ) T`, `Eᴴ E = 1` and `(1 ⊗ E)ᴴ T (E ⊗ 1) = S`, `Σ_w E(w, z) T_(x w) = Σ_k E(x, k) S_(k z)`. -/
theorem codeBlock_row_of_keep (T : Matrix (Y × X) (X × Y) ℂ) (E : Matrix X H ℂ) (S : Matrix (Y × H) (H × Y) ℂ)
    (hiso : Eᴴ * E = 1)
    (hkeep : T * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Eᴴ)) * T)
    (hS : ((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ * T * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = S) (x : X) (z : H) :
    ∑ w, E w z • codeBlock T x w = ∑ k, E x k • codeBlock S k z := by
  subst hS
  exact codeBlock_row_of_intertwine T E _ (pass_mul_emb_of_keep T E hiso hkeep) x z

/-- **The adjoint of an isometry with kept range is natural from a passage to its compression**: from
`T (v vᴴ ⊗ 1) = (1 ⊗ v vᴴ) T` and `vᴴ v = 1`, `((1 ⊗ vᴴ) T (v ⊗ 1)) (vᴴ ⊗ 1) = (1 ⊗ vᴴ) T`. -/
theorem compress_adj_natural {k : ℕ} (T : Matrix (Y × H) (H × Y) ℂ) (v : Matrix H (Fin k) ℂ) (hiso : vᴴ * v = 1)
    (hkeep : MatrixPassNatural T T (v * vᴴ)) :
    MatrixPassNatural T (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) vᴴ := by
  unfold MatrixPassNatural at hkeep ⊢
  have e1 : (v ⊗ₖ (1 : Matrix Y Y ℂ)) * (vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = (v * vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (v * vᴴ)) = (1 : Matrix Y Y ℂ) ⊗ₖ vᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  rw [Matrix.mul_assoc _ (v ⊗ₖ (1 : Matrix Y Y ℂ)), e1, Matrix.mul_assoc, hkeep, ← Matrix.mul_assoc, e2]

/-- **A matrix natural for two passages carries their blocks** (the square of `plain_of_factor`): from
`S_J (f ⊗ 1) = (1 ⊗ f) S_Z`, `Σ_ℓ f(h, ℓ) S_Z(ℓ, z) = Σ_y f(y, z) S_J(h, y)`. -/
theorem passNatural_codeBlock (SZ : Matrix (Y × H) (H × Y) ℂ) (SJ : Matrix (Y × X) (X × Y) ℂ) (f : Matrix X H ℂ)
    (hf : MatrixPassNatural SZ SJ f) (h : X) (z : H) :
    ∑ l, f h l • codeBlock SZ l z = ∑ y, f y z • codeBlock SJ h y :=
  (codeBlock_row_of_intertwine SJ f SZ hf h z).symm

/-- **The Gram matrix of natural columns is natural**: for `f` natural from `S_Z` to `S_J`, `fᴴ` natural back and
`V Vᴴ` natural for `S_Z`, `(f V) (f V)ᴴ` is natural for `S_J`. -/
theorem gram_passNatural {I : Type} [Fintype I] (SZ : Matrix (Y × H) (H × Y) ℂ) (SJ : Matrix (Y × X) (X × Y) ℂ)
    (f : Matrix X H ℂ) (V : Matrix H I ℂ) (hf : MatrixPassNatural SZ SJ f) (hfa : MatrixPassNatural SJ SZ fᴴ)
    (hV : MatrixPassNatural SZ SZ (V * Vᴴ)) : MatrixPassNatural SJ SJ ((f * V) * (f * V)ᴴ) := by
  have e : (f * V) * (f * V)ᴴ = f * ((V * Vᴴ) * fᴴ) := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e]
  exact hf.mul (hV.mul hfa)

/-- **The Gram matrix of natural columns commutes with the blocks of the passage** (the input `hS`
of `closure_of_middle`): `Σ_ℓ U(ℓ, h) S_J(i, ℓ) = Σ_ℓ U(i, ℓ) S_J(ℓ, h)` for `U = (f V)(f V)ᴴ`. -/
theorem gram_codeBlock {I : Type} [Fintype I] (SZ : Matrix (Y × H) (H × Y) ℂ) (SJ : Matrix (Y × X) (X × Y) ℂ)
    (f : Matrix X H ℂ) (V : Matrix H I ℂ) (hf : MatrixPassNatural SZ SJ f) (hfa : MatrixPassNatural SJ SZ fᴴ)
    (hV : MatrixPassNatural SZ SZ (V * Vᴴ)) (i h : X) :
    ∑ l, ((f * V) * (f * V)ᴴ) l h • codeBlock SJ i l = ∑ l, ((f * V) * (f * V)ᴴ) i l • codeBlock SJ l h :=
  codeBlock_row_of_intertwine SJ _ SJ (gram_passNatural SZ SJ f V hf hfa hV) i h

/-- **The Gram matrix of a natural map on the whole code commutes with the blocks of the passage** (`U = f fᴴ`). -/
theorem gram_codeBlock_whole (SZ : Matrix (Y × H) (H × Y) ℂ) (SJ : Matrix (Y × X) (X × Y) ℂ) (f : Matrix X H ℂ)
    (hf : MatrixPassNatural SZ SJ f) (hfa : MatrixPassNatural SJ SZ fᴴ) (i h : X) :
    ∑ l, (f * fᴴ) l h • codeBlock SJ i l = ∑ l, (f * fᴴ) i l • codeBlock SJ l h := by
  have e := gram_codeBlock SZ SJ f (1 : Matrix H H ℂ) hf hfa
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]; exact MatrixPassNatural.one SZ) i h
  simpa only [Matrix.mul_one] using e

/-- **The adjoint of a push-forward along an isometry with kept range is natural**: for `R` natural from `T_Z` to
`T_J` and `M = (vᴴ R)ᴴ`, `Mᴴ` is natural from `T_Z` to the compression `(1 ⊗ vᴴ) T_J (v ⊗ 1)`. -/
theorem push_adj_natural {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k : ℕ}
    (TZ : Matrix (Y × A) (A × Y) ℂ) (TJ : Matrix (Y × B) (B × Y) ℂ) (R : Matrix B A ℂ) (v : Matrix B (Fin k) ℂ)
    (hiso : vᴴ * v = 1) (hkeep : MatrixPassNatural TJ TJ (v * vᴴ)) (h₀ : MatrixPassNatural TZ TJ R)
    (M : Matrix A (Fin k) ℂ) (hM : M = (vᴴ * R)ᴴ) :
    MatrixPassNatural TZ (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * TJ * (v ⊗ₖ (1 : Matrix Y Y ℂ))) Mᴴ := by
  subst hM
  rw [Matrix.conjTranspose_conjTranspose]
  exact (compress_adj_natural TJ v hiso hkeep).mul h₀

/-- **The adjoint of a scaled adjoint is natural where the map is**: `(c Mᴴ)ᴴ = conj(c) M`. -/
theorem smul_adj_natural {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (TJ : Matrix (Y × B) (B × Y) ℂ)
    (TZ : Matrix (Y × A) (A × Y) ℂ) (M : Matrix A B ℂ) (hM : MatrixPassNatural TJ TZ M) (c : ℂ) :
    MatrixPassNatural TJ TZ (c • Mᴴ)ᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
  exact hM.smul (star c)

/-- **The square of a scaled adjoint in blocks**: for `f = c Mᴴ` natural from `S_Z` to `S_J`,
`Σ_ℓ c conj(M(ℓ, h)) S_Z(ℓ, z) = Σ_y c conj(M(z, y)) S_J(h, y)`. -/
theorem smul_adj_codeBlock (SZ : Matrix (Y × H) (H × Y) ℂ) (SJ : Matrix (Y × X) (X × Y) ℂ) (M : Matrix H X ℂ)
    (c : ℂ) (hf : MatrixPassNatural SZ SJ (c • Mᴴ)) (h : X) (z : H) :
    ∑ l, (c * star (M l h)) • codeBlock SZ l z = ∑ y, (c * star (M z y)) • codeBlock SJ h y := by
  have e := passNatural_codeBlock SZ SJ _ hf h z
  simpa only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] using e

end SymPlGH.Evaluation.Odd.Record
