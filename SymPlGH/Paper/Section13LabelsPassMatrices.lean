module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Corollary 13.8(a): the passage of the matrices of a colour wire

Let `h` be a passage of the colour wire `V` (or of a label wire as in Theorem 13.6) through a wire `X`, with the
entries `h_{x'x}` (`passageBlock h x' x`): projections, orthogonal along rows and along columns, with row and
column sums `1` (Lemma 13.4, `CheckerboardBlockProjections`). The map `T := (h ⊗ 1)(1 ⊗ h)`, which passes both
factors of `V ⊗ V`, the matrices of `V`, through `X`, is `successiveCablePassage h h`:
`T (e_x e_z^* ⊗ ξ) = ∑_{x', z'} h_{x'x} h_{z'z} ξ ⊗ e_{x'} e_{z'}^*`. Corollary 13.8(a) states four properties of
`T` on all matrices:

* `matPass_one`, `matPass_ones`: the identity matrix and the matrix `𝟙𝟙^*` pass unchanged;
* `matPass_mul`: the product of matrices is respected, in the sense of the second condition of (13.passage) with
  the product of matrices in the place of `cp^*`: `T (Y Z ⊗ ξ) = (1 ⊗ mul)(T ⊗ 1)(1 ⊗ T)(Y ⊗ Z ⊗ ξ)`;
* `matPass_adjoint`: adjoints are respected, `S_{ζξ}(Y)^* = S_{ξζ}(Y^*)` for `S_{ζξ}(Y) := (ζ^* ⊗ 1) T (Y ⊗ ξ)`;
* `matPass_applied`: (13.applied), `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`, `ev` applying a matrix to `𝟙`.

`matrices_pass` collects them. The rest of (a) (the restriction to a passage of the label wire, through which
`e_0` passes unchanged) is `FramedProductData.labelWire_labelsPass`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelsPassMatrices

open Matrix SymPlGH.CopyPartition
open scoped Matrix

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-- The vector `Y ⊗ ξ` of `(V ⊗ V) ⊗ X`, the matrix `Y` read as a vector of `V ⊗ V`. -/
def matIn (Y : Matrix I I ℂ) (ξ : X → ℂ) : (I × I) × X → ℂ := fun p => Y p.1.1 p.1.2 * ξ p.2

/-- The vector `ξ ⊗ Y` of `X ⊗ (V ⊗ V)`. -/
def matOut (ξ : X → ℂ) (Y : Matrix I I ℂ) : X × (I × I) → ℂ := fun p => ξ p.1 * Y p.2.1 p.2.2

/-- `T = (h ⊗ 1)(1 ⊗ h)`, the passage of the matrices of `V` through `X`. -/
abbrev matricesPass (h : Matrix (X × I) (I × X) ℂ) : Matrix (X × (I × I)) ((I × I) × X) ℂ :=
  successiveCablePassage h h

/-- The operator `∑_{x,z} Y_{xz} h_{x'x} h_{z'z}` on `X`, the coefficient of `e_{x'} e_{z'}^*` in `T (Y ⊗ ·)`. -/
def passCoef (h : Matrix (X × I) (I × X) ℂ) (Y : Matrix I I ℂ) (x' z' : I) : Matrix X X ℂ :=
  ∑ x, ∑ z, Y x z • (passageBlock h x' x * passageBlock h z' z)

theorem matPass_mulVec (h : Matrix (X × I) (I × X) ℂ) (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I) :
    (matricesPass h *ᵥ matIn Y ξ) (w, (x', z')) = (passCoef h Y x' z' *ᵥ ξ) w := by
  simp only [matricesPass, successiveCablePassage, matIn, passCoef, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by ring

theorem sum_mulVec_apply' {ι : Type} (s : Finset ι) (f : ι → Matrix X X ℂ) (ξ : X → ℂ) (w : X) :
    ∑ i ∈ s, (f i *ᵥ ξ) w = ((∑ i ∈ s, f i) *ᵥ ξ) w := by
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `S_{ζξ}(Y) := (ζ^* ⊗ 1) T (Y ⊗ ξ)`, a matrix of `V`. -/
def matrixSlice (h : Matrix (X × I) (I × X) ℂ) (ζ ξ : X → ℂ) (Y : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun x' z' => ∑ w, star (ζ w) * (matricesPass h *ᵥ matIn Y ξ) (w, (x', z'))

variable {h : Matrix (X × I) (I × X) ℂ} (hb : CheckerboardBlockProjections h)
include hb

/-- **The identity matrix passes unchanged**: `T (1 ⊗ ξ) = ξ ⊗ 1`. -/
theorem matPass_one (ξ : X → ℂ) : matricesPass h *ᵥ matIn (1 : Matrix I I ℂ) ξ = matOut ξ 1 := by
  funext ⟨w, x', z'⟩
  rw [matPass_mulVec]
  have : passCoef h (1 : Matrix I I ℂ) x' z' = if x' = z' then 1 else 0 := by
    simp only [passCoef, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    simp only [hb.columnProduct]
    by_cases e : x' = z'
    · subst e; simp [hb.rowSum]
    · simp [e]
  rw [this]
  by_cases e : x' = z' <;> simp [e, matOut, Matrix.one_apply]

/-- **The matrix `𝟙𝟙^*` passes unchanged**. -/
theorem matPass_ones (ξ : X → ℂ) :
    matricesPass h *ᵥ matIn (Matrix.of fun (_ _ : I) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1) := by
  funext ⟨w, x', z'⟩
  rw [matPass_mulVec]
  have : passCoef h (Matrix.of fun (_ _ : I) => (1 : ℂ)) x' z' = 1 := by
    simp only [passCoef, Matrix.of_apply, one_smul]
    rw [← Finset.sum_mul_sum, hb.rowSum, hb.rowSum, Matrix.one_mul]
  rw [this]
  simp [matOut]

/-- **The product of matrices is respected**, in the sense of the second condition of (13.passage) with the
product of matrices in the place of `cp^*`: `T (Y Z ⊗ ξ)` is `(1 ⊗ mul)(T ⊗ 1)(1 ⊗ T)(Y ⊗ Z ⊗ ξ)`, the vector
whose coefficient at `w ⊗ e_{x'} e_{z'}^*` is `∑_u ∑_{y''} T(Y ⊗ e_u)_{w, x' y''} T(Z ⊗ ξ)_{u, y'' z'}`. -/
theorem matPass_mul (Y Z : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I) :
    (matricesPass h *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
      ∑ u, ∑ y'', (matricesPass h *ᵥ matIn Y (Pi.single u 1)) (w, (x', y'')) *
        (matricesPass h *ᵥ matIn Z ξ) (u, (y'', z')) := by
  simp only [matPass_mulVec]
  have rhs : ∀ y'', ∑ u, (passCoef h Y x' y'' *ᵥ Pi.single u 1) w * (passCoef h Z y'' z' *ᵥ ξ) u =
      ((passCoef h Y x' y'' * passCoef h Z y'' z') *ᵥ ξ) w := by
    intro y''
    have e : ∀ u, (passCoef h Y x' y'' *ᵥ Pi.single u 1) w = passCoef h Y x' y'' w u := by
      intro u; simp [mulVec, dotProduct, Pi.single_apply]
    simp only [e]
    rw [← Matrix.mulVec_mulVec]
    rfl
  rw [Finset.sum_comm]
  simp only [rhs]
  rw [sum_mulVec_apply' Finset.univ (fun y'' => passCoef h Y x' y'' * passCoef h Z y'' z')]
  congr 2
  symm
  have mid : ∀ y y' : I, ∑ y'', passageBlock h y'' y * passageBlock h y'' y' = if y = y' then 1 else 0 := by
    intro y y'
    simp only [hb.rowProduct]
    by_cases e : y = y'
    · subst e; simp [hb.columnSum]
    · simp [e]
  have key : ∀ x y y' z, ∑ y'', (passageBlock h x' x * passageBlock h y'' y) *
      (passageBlock h y'' y' * passageBlock h z' z) =
        if y = y' then passageBlock h x' x * passageBlock h z' z else 0 := by
    intro x y y' z
    have e : ∀ y'', (passageBlock h x' x * passageBlock h y'' y) * (passageBlock h y'' y' * passageBlock h z' z) =
        passageBlock h x' x * (passageBlock h y'' y * passageBlock h y'' y') * passageBlock h z' z := by
      intro y''; simp only [Matrix.mul_assoc]
    simp only [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum, mid]
    by_cases hy : y = y' <;> simp [hy]
  calc ∑ y'', passCoef h Y x' y'' * passCoef h Z y'' z'
      = ∑ y'', ∑ x, ∑ y, ∑ y', ∑ z, (Y x y * Z y' z) •
          ((passageBlock h x' x * passageBlock h y'' y) * (passageBlock h y'' y' * passageBlock h z' z)) := by
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [passCoef, passCoef, Finset.sum_mul]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_smul_comm]
    _ = ∑ x, ∑ y, ∑ y', ∑ z, (Y x y * Z y' z) • ∑ y'',
          ((passageBlock h x' x * passageBlock h y'' y) * (passageBlock h y'' y' * passageBlock h z' z)) := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x, ∑ y, ∑ z, (Y x y * Z y z) • (passageBlock h x' x * passageBlock h z' z) := by
        simp only [key]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy; simp [Ne.symm hy]
        · simp
    _ = passCoef h (Y * Z) x' z' := by
        simp only [passCoef, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]

omit hb in
theorem star_dot_mulVec (ζ ξ : X → ℂ) (M : Matrix X X ℂ) :
    star (star ζ ⬝ᵥ (M *ᵥ ξ)) = star ξ ⬝ᵥ (Mᴴ *ᵥ ζ) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Pi.star_apply, conjTranspose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit hb in
theorem slice_apply (ζ ξ : X → ℂ) (Y : Matrix I I ℂ) (x' z' : I) :
    matrixSlice h ζ ξ Y x' z' = star ζ ⬝ᵥ (passCoef h Y x' z' *ᵥ ξ) := by
  simp only [matrixSlice, Matrix.of_apply, matPass_mulVec, dotProduct, Pi.star_apply]

/-- **Adjoints are respected**: `S_{ζξ}(Y)^* = S_{ξζ}(Y^*)` for every matrix `Y`. -/
theorem matPass_adjoint (ζ ξ : X → ℂ) (Y : Matrix I I ℂ) : (matrixSlice h ζ ξ Y)ᴴ = matrixSlice h ξ ζ Yᴴ := by
  ext x' z'
  rw [conjTranspose_apply, slice_apply, slice_apply, star_dot_mulVec]
  congr 2
  have herm : ∀ a b, (passageBlock h a b)ᴴ = passageBlock h a b := fun a b => (hb.hermitian a b).eq
  simp only [passCoef, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, herm, conjTranspose_apply]
  rw [Finset.sum_comm]

/-- **(13.applied)**: `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`, where `ev` applies a matrix to the vector `𝟙`. -/
theorem matPass_applied (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' : I) :
    ∑ z', (matricesPass h *ᵥ matIn Y ξ) (w, (x', z')) =
      (h *ᵥ fun p : I × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x') := by
  simp only [matPass_mulVec]
  rw [sum_mulVec_apply' Finset.univ (fun z' => passCoef h Y x' z')]
  have : ∑ z', passCoef h Y x' z' = ∑ x, ∑ z, Y x z • passageBlock h x' x := by
    simp only [passCoef]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.smul_sum, ← Finset.mul_sum, hb.columnSum, Matrix.mul_one]
  rw [this]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, passageBlock]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by ring

/-- **Corollary 13.8(a), the four properties of `T` on all matrices and (13.applied)**: for a passage `h` of the
colour wire through `X` with entries as in Lemma 13.4, the map `T = (h ⊗ 1)(1 ⊗ h)` carries the identity
matrix and the matrix `𝟙𝟙^*` across unchanged, respects the product of matrices and their adjoints, and satisfies
`(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`. -/
theorem matrices_pass :
    (∀ ξ : X → ℂ, matricesPass h *ᵥ matIn (1 : Matrix I I ℂ) ξ = matOut ξ 1) ∧
    (∀ ξ : X → ℂ, matricesPass h *ᵥ matIn (Matrix.of fun (_ _ : I) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
    (∀ (Y Z : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I),
      (matricesPass h *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
        ∑ u, ∑ y'', (matricesPass h *ᵥ matIn Y (Pi.single u 1)) (w, (x', y'')) *
          (matricesPass h *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
    (∀ (ζ ξ : X → ℂ) (Y : Matrix I I ℂ), (matrixSlice h ζ ξ Y)ᴴ = matrixSlice h ξ ζ Yᴴ) ∧
    (∀ (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' : I),
      ∑ z', (matricesPass h *ᵥ matIn Y ξ) (w, (x', z')) =
        (h *ᵥ fun p : I × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) :=
  ⟨matPass_one hb, matPass_ones hb, matPass_mul hb, matPass_adjoint hb, matPass_applied hb⟩

end SymPlGH.Paper.LabelsPassMatrices
