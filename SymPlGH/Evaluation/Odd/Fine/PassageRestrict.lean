module

public import SymPlGH.Evaluation.Odd.Fine.BankTransport

/-!
# The full-frame padded passage on the range of its supporting projection (Lemma 15.16)

Lemma 15.16 and its padding (the padded relative crossing conjugated by the two
presentations is an ordinary unitary `D_L ⊗ Z_T → Z_T ⊗ D_L`).

Let `c : Z ⊗ X → X ⊗ Z` be a unitary passage of the frame `X` past `Z` (`Π = passInMat c Y` moves `Z` to the front),
`E` a projection on `X ⊗ Y` and `N : X ⊗ Z ⊗ Y → X ⊗ Y ⊗ Z` with `Nᴴ N = Πᴴ (1_Z ⊗ E) Π` (the left tensor rule of
`E`) and `N Nᴴ = E ⊗ 1_Z` (the right tensor rule). Then `N Πᴴ` is a partial isometry from `1_Z ⊗ E` onto `E ⊗ 1_Z`,
and on the range of `E` through an isometry `ι` (`ι ιᴴ = E`, `ιᴴ ι = 1`) the passage
`rangePass c N ι = (ι ⊗ 1_Z)ᴴ N Πᴴ (1_Z ⊗ ι)` is unitary (`rangePass_unitary`): the full-frame padded passage `c^A` is
an ordinary unitary on `D ⊗ ran E_T`.

When `N` read through coordinates `J` of a subspace of the range of `E` and two presentations is a passage `C`,
`N Πᴴ (1 ⊗ J) P = (J ⊗ 1) P' M` (`passage_of_present`), the restricted passage reduces to `C = P' M Pᴴ`:
`c^A (1 ⊗ J_T) = (J_T ⊗ 1) C` with `J_T = ιᴴ J` (`rangePass_reduce`, `rangePass_present`), and
`(J_Tᴴ ⊗ 1) c^A = C (1 ⊗ J_Tᴴ)` (`rangePass_reduce_adj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {X Z Y K : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K]

/-- **The isometry `ι ⊗ 1_Z`** from `K ⊗ Z` to `X ⊗ (Y ⊗ Z)`. -/
def outIsom (ι : Matrix (X × Y) K ℂ) (Z : Type) [DecidableEq Z] : Matrix (X × (Y × Z)) (K × Z) ℂ :=
  (ι ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc X Y Z).symm id

/-- The right tensor rule is the Kronecker product with the identity, reassociated. -/
theorem rtensorMat_eq_submatrix (g : Matrix (X × Y) (X × Y) ℂ) :
    rtensorMat g Z = (g ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc X Y Z).symm (Equiv.prodAssoc X Y Z).symm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  rfl

/-- The output isometry of `ι` times its adjoint is the range projection of `ι` tensored on the
    right with `Z`. -/
theorem outIsom_mul_conjTranspose (ι : Matrix (X × Y) K ℂ) :
    outIsom ι Z * (outIsom ι Z)ᴴ = rtensorMat (ι * ιᴴ) Z := by
  rw [outIsom, conjTranspose_submatrix, rtensorMat_eq_submatrix]
  change (ι ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc X Y Z).symm (Equiv.refl (K × Z)) *
      (ι ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ.submatrix (Equiv.refl (K × Z)) (Equiv.prodAssoc X Y Z).symm = _
  rw [submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

/-- The adjoint of the output isometry of `ι` times that of `J` is `ιᴴ J` tensored with the
    identity on `Z`. -/
theorem conjTranspose_outIsom_mul_outIsom {K' : Type} [Fintype K'] (ι : Matrix (X × Y) K ℂ)
    (J : Matrix (X × Y) K' ℂ) :
    (outIsom ι Z)ᴴ * outIsom J Z = (ιᴴ * J) ⊗ₖ (1 : Matrix Z Z ℂ) := by
  rw [outIsom, outIsom, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

/-- The Gram matrix of the output isometry of `ι` is the Gram matrix of `ι` tensored with the
    identity on `Z`. -/
theorem conjTranspose_outIsom_mul (ι : Matrix (X × Y) K ℂ) :
    (outIsom ι Z)ᴴ * outIsom ι Z = (ιᴴ * ι) ⊗ₖ (1 : Matrix Z Z ℂ) :=
  conjTranspose_outIsom_mul_outIsom ι ι

/-- A matrix of the first factor passes the isometry `ι ⊗ 1_Z`. -/
theorem kron_mul_outIsom {X' : Type} [Fintype X'] [DecidableEq X'] (A : Matrix X' X ℂ) (ι : Matrix (X × Y) K ℂ) :
    (A ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * outIsom ι Z = outIsom ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * ι) Z := by
  ext ⟨x', y, z⟩ ⟨c, z'⟩
  simp only [outIsom, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply, id, Prod.mk.injEq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.sum_eq_single z]
  · by_cases hy : y = y₂ <;> simp [hy]
  · intro z₂ _ hz
    simp [Ne.symm hz]
  · simp

/-- **The padded passage on the range of its supporting projection**: `(ι ⊗ 1_Z)ᴴ N Πᴴ (1_Z ⊗ ι)`. -/
def rangePass (c : Matrix (Z × X) (X × Z) ℂ) (N : Matrix (X × (Y × Z)) (X × (Z × Y)) ℂ)
    (ι : Matrix (X × Y) K ℂ) : Matrix (K × Z) (Z × K) ℂ :=
  (outIsom ι Z)ᴴ * N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ι)

/-- **The padded passage is unitary on the range of its supporting projection** (Lemma 15.16):
for a unitary passage
of the frame, `N` with the left tensor rule of `E` as Gram matrix and the right tensor rule as co-Gram matrix, and an
isometry onto the range of the projection `E`. -/
theorem rangePass_unitary {c : Matrix (Z × X) (X × Z) ℂ} (hc : c * cᴴ = 1) {E : Matrix (X × Y) (X × Y) ℂ}
    (hE : E * E = E) {N : Matrix (X × (Y × Z)) (X × (Z × Y)) ℂ} (gram : Nᴴ * N = ltensorMat c E)
    (cogram : N * Nᴴ = rtensorMat E Z) {ι : Matrix (X × Y) K ℂ} (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = E) :
    (rangePass c N ι)ᴴ * rangePass c N ι = 1 ∧ rangePass c N ι * (rangePass c N ι)ᴴ = 1 := by
  have hT : passInMat c Y * (passInMat c Y)ᴴ = 1 := passInMat_mul_adj c hc
  have hO : outIsom ι Z * (outIsom ι Z)ᴴ = N * Nᴴ := by rw [outIsom_mul_conjTranspose, range, cogram]
  have hO' : (outIsom ι Z)ᴴ * outIsom ι Z = 1 := by
    rw [conjTranspose_outIsom_mul, iso, one_kronecker_one]
  have hI : ((1 : Matrix Z Z ℂ) ⊗ₖ ι) * ((1 : Matrix Z Z ℂ) ⊗ₖ ι)ᴴ = (1 : Matrix Z Z ℂ) ⊗ₖ E := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, range]
  have hI' : ((1 : Matrix Z Z ℂ) ⊗ₖ ι)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ E) * ((1 : Matrix Z Z ℂ) ⊗ₖ ι) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, ← range, ← Matrix.mul_assoc, iso, Matrix.one_mul, iso, one_kronecker_one]
  have hNN : Nᴴ * (N * Nᴴ) * N = ltensorMat c E := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Nᴴ * N), gram, ← ltensorMat_mul c hc, hE]
  have hNN' : N * (Nᴴ * N) * Nᴴ = rtensorMat E Z := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (N * Nᴴ), cogram, ← rtensorMat_mul, hE]
  have hL : passInMat c Y * ltensorMat c E * (passInMat c Y)ᴴ = (1 : Matrix Z Z ℂ) ⊗ₖ E := by
    unfold ltensorMat
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT, Matrix.one_mul, Matrix.mul_assoc, hT, Matrix.mul_one]
  constructor
  · unfold rangePass
    calc ((outIsom ι Z)ᴴ * N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ι))ᴴ *
          ((outIsom ι Z)ᴴ * N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ι))
        = ((1 : Matrix Z Z ℂ) ⊗ₖ ι)ᴴ * (passInMat c Y * (Nᴴ * (outIsom ι Z * (outIsom ι Z)ᴴ) * N) *
            (passInMat c Y)ᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ ι) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hO, hNN, hL, hI']
  · unfold rangePass
    calc (outIsom ι Z)ᴴ * N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ι) *
          ((outIsom ι Z)ᴴ * N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ι))ᴴ
        = (outIsom ι Z)ᴴ * (N * ((passInMat c Y)ᴴ * (((1 : Matrix Z Z ℂ) ⊗ₖ ι) * ((1 : Matrix Z Z ℂ) ⊗ₖ ι)ᴴ) *
            passInMat c Y) * Nᴴ) * outIsom ι Z := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (outIsom ι Z)ᴴ * (N * (Nᴴ * N) * Nᴴ) * outIsom ι Z := by
          rw [hI, gram]
          rfl
      _ = 1 := by
          rw [hNN', ← range, ← outIsom_mul_conjTranspose, ← Matrix.mul_assoc, hO', Matrix.one_mul, hO']

/-- **The restricted passage reduces to a passage `C` of a subspace** (Lemma 15.16): if
`N Πᴴ (1_Z ⊗ J) = (J ⊗ 1_Z) C`
for coordinates `J` of a subspace of the range of `E`, then on the range of `E` through `ι` the restricted passage
satisfies `c^A (1 ⊗ J_T) = (J_T ⊗ 1) C` with `J_T = ιᴴ J`. -/
theorem rangePass_reduce {W : Type} [Fintype W] [DecidableEq W] {c : Matrix (Z × X) (X × Z) ℂ}
    {N : Matrix (X × (Y × Z)) (X × (Z × Y)) ℂ} {E : Matrix (X × Y) (X × Y) ℂ} {ι : Matrix (X × Y) K ℂ}
    {J : Matrix (X × Y) W ℂ} {C : Matrix (W × Z) (Z × W) ℂ}
    (h : N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ J) = outIsom J Z * C) (hE : E * J = J)
    (range : ι * ιᴴ = E) :
    rangePass c N ι * ((1 : Matrix Z Z ℂ) ⊗ₖ (ιᴴ * J)) = ((ιᴴ * J) ⊗ₖ (1 : Matrix Z Z ℂ)) * C := by
  have hJ : ι * (ιᴴ * J) = J := by rw [← Matrix.mul_assoc, range, hE]
  unfold rangePass
  rw [Matrix.mul_assoc _ ((1 : Matrix Z Z ℂ) ⊗ₖ ι), ← mul_kronecker_mul, Matrix.one_mul, hJ, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc N, h, ← Matrix.mul_assoc, conjTranspose_outIsom_mul_outIsom]

/-- **A passage read through two presentations**: if `N Πᴴ (1 ⊗ J) P = (J ⊗ 1) P' M` for a coisometry `P`, then
`N Πᴴ (1 ⊗ J) = (J ⊗ 1) (P' M Pᴴ)`. -/
theorem passage_of_present {W A A' : Type} [Fintype W] [DecidableEq W] [Fintype A] [Fintype A']
    {c : Matrix (Z × X) (X × Z) ℂ} {N : Matrix (X × (Y × Z)) (X × (Z × Y)) ℂ} {J : Matrix (X × Y) W ℂ}
    {Pl : Matrix (Z × W) A ℂ} {Pr : Matrix (W × Z) A' ℂ} {M : Matrix A' A ℂ}
    (h : N * ((passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ J) * Pl) = outIsom J Z * Pr * M) (hPl : Pl * Plᴴ = 1) :
    N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ J) = outIsom J Z * (Pr * M * Plᴴ) := by
  calc N * (passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ J)
      = N * ((passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ J) * Pl) * Plᴴ := by
        simp only [Matrix.mul_assoc, hPl, Matrix.mul_one]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

/-- **The restricted passage reduces to a passage read through two presentations** (Lemma 15.16, the padded passage
and its restriction): with `N Πᴴ (1 ⊗ J) P = (J ⊗ 1) P' M`, `P` a coisometry, `E J = J` and `ι ιᴴ = E`, the restricted
passage satisfies `c^A (1 ⊗ J_T) = (J_T ⊗ 1) (P' M Pᴴ)` with `J_T = ιᴴ J`. -/
theorem rangePass_present {W A A' : Type} [Fintype W] [DecidableEq W] [Fintype A] [Fintype A']
    {c : Matrix (Z × X) (X × Z) ℂ} {N : Matrix (X × (Y × Z)) (X × (Z × Y)) ℂ} {E : Matrix (X × Y) (X × Y) ℂ}
    {ι : Matrix (X × Y) K ℂ} {J : Matrix (X × Y) W ℂ} {Pl : Matrix (Z × W) A ℂ} {Pr : Matrix (W × Z) A' ℂ}
    {M : Matrix A' A ℂ}
    (h : N * ((passInMat c Y)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ J) * Pl) = outIsom J Z * Pr * M) (hPl : Pl * Plᴴ = 1)
    (hE : E * J = J) (range : ι * ιᴴ = E) :
    rangePass c N ι * ((1 : Matrix Z Z ℂ) ⊗ₖ (ιᴴ * J)) = ((ιᴴ * J) ⊗ₖ (1 : Matrix Z Z ℂ)) * (Pr * M * Plᴴ) :=
  rangePass_reduce (passage_of_present h hPl) hE range

/-- **The adjoint form of the reduction**: `(J_Tᴴ ⊗ 1) c^A = C (1 ⊗ J_Tᴴ)` when `c^A` is an isometry and `C` a
coisometry. -/
theorem rangePass_reduce_adj {W : Type} [Fintype W] [DecidableEq W] {c : Matrix (Z × X) (X × Z) ℂ}
    {N : Matrix (X × (Y × Z)) (X × (Z × Y)) ℂ} {ι : Matrix (X × Y) K ℂ} {JT : Matrix K W ℂ}
    {C : Matrix (W × Z) (Z × W) ℂ}
    (h : rangePass c N ι * ((1 : Matrix Z Z ℂ) ⊗ₖ JT) = (JT ⊗ₖ (1 : Matrix Z Z ℂ)) * C)
    (hiso : (rangePass c N ι)ᴴ * rangePass c N ι = 1) (hC : C * Cᴴ = 1) :
    (JTᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * rangePass c N ι = C * ((1 : Matrix Z Z ℂ) ⊗ₖ JTᴴ) := by
  have h' := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h'
  calc (JTᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * rangePass c N ι
      = C * Cᴴ * (JTᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * rangePass c N ι := by rw [hC, Matrix.one_mul]
    _ = C * (((1 : Matrix Z Z ℂ) ⊗ₖ JTᴴ) * (rangePass c N ι)ᴴ) * rangePass c N ι := by
        rw [h']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hiso, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Fine
