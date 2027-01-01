module

public import SymPlGH.Evaluation.Frames.Opened
public import SymPlGH.Evaluation.Odd.Record.NestedPairProduct
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Fine.PhysicalInputs
public import SymPlGH.Evaluation.Odd.Structure.IsoRangeFrobenius

/-!
# Uniform orthogonal atoms as a COPY algebra in coordinates (Lemma 15.16; Lemma 15.17)

Lemma 15.16 (the code of a maximal anchored expectation is spanned by its atoms, which
multiply as orthogonal idempotents), Lemma 15.17 (the bundle of a lifted maximal code).

* `coordCopyCap I`, `coordCopyCup I`: the cap `μ η^*` and the cup `η μ^*` of the COPY algebra of a finite set `I`,
  with matrices `δ_ab` (`coordCopyCap_mat`, `coordCopyCup_mat`);
* `pairMul_mat`: the product of the pair algebra of `I` (contracting the middle letters by the COPY cap) carries
  `e_(a,b) ⊗ e_(c,e)` to `δ_bc e_(a,e)`; on two families of columns it is the composition of their matrices
  (`pairMat_mul_kronecker_apply`).

For a finite family of hermitian orthogonal idempotents `P_g` of `I × I` matrices summing to `1`, all of trace `r`:

* `atomIso P r : G → I ⊗ I`, the columns `vec P_g / √r`, an isometry (`atomIso_iso`) whose range projection is
  `Σ_g r⁻¹ vec P_g vec P_gᴴ` (`atomIso_range_mat`);
* `atomIso_pairMul`: **the pair product carries two atom columns to `r^{-1/2}` times the COPY product of the atoms**;
* `atomIso_cup`: **the COPY cup of `I` is `√r` times the atom column of the COPY unit of the atoms**;
* `UniformAtoms I Q`: such a family whose range projection is `Q` (`UniformAtoms.ofMat_eq`), with the facts above for
  its isometry `UniformAtoms.iso`;
* `coordCopyCap_eq_ofMat`, `coordCopyCup_eq_ofMat`: the cap and the cup of the coordinate COPY product and the column
  of ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- **The COPY product of the coordinates read as a map** is the COPY product of the frames. -/
theorem ofMat_coordinateCopy :
    Coord.ofMat (X := Coord.of I ⊗ Coord.of I) (Y := Coord.of I) (SymPlGH.CopyPartition.coordinateCopy (C := I))ᴴ =
      Coord.copyMul I := by
  rw [coordinateCopy_eq_copyMatrix]
  rfl

/-- **The column of ones read as a state** is the unit of the COPY algebra. -/
theorem ofMat_onesCol : Coord.ofMat (X := 𝟙_ Coord) (Y := Coord.of I) (onesCol I) = Coord.state (eta I) := rfl

/-- **The COPY cap of a finite set**: `μ η^*`, the pairing `(a, b) ↦ δ_ab`. -/
abbrev coordCopyCap (I : Type) [Fintype I] [DecidableEq I] : Coord.of I ⊗ Coord.of I ⟶ 𝟙_ Coord :=
  Coord.copyMul I ≫ Coord.dagger.adjoint (Coord.state (eta I))

/-- **The COPY cup of a finite set**: `η μ^*`, the vector `Σ_a e_a ⊗ e_a`. -/
abbrev coordCopyCup (I : Type) [Fintype I] [DecidableEq I] : 𝟙_ Coord ⟶ Coord.of I ⊗ Coord.of I :=
  Coord.state (eta I) ≫ Coord.dagger.adjoint (Coord.copyMul I)

/-- The matrix of the COPY cap is the diagonal indicator row. -/
theorem coordCopyCap_mat :
    Coord.mat (coordCopyCap I) = Matrix.of fun (_ : PUnit) (q : I × I) => if q.1 = q.2 then (1 : ℂ) else 0 := by
  change (Matrix.of fun (_ : I) (_ : PUnit) => (1 : ℂ))ᴴ * (copyMatrix I)ᴴ = _
  ext u ⟨a, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, copyMatrix, star_one, one_mul,
    apply_ite star, star_zero]
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => h (hx.1.trans hx.2.symm)

/-- The matrix of the COPY cup is the diagonal indicator column. -/
theorem coordCopyCup_mat :
    Coord.mat (coordCopyCup I) = Matrix.of fun (q : I × I) (_ : PUnit) => if q.1 = q.2 then (1 : ℂ) else 0 := by
  change ((copyMatrix I)ᴴ)ᴴ * (Matrix.of fun (_ : I) (_ : PUnit) => (1 : ℂ)) = _
  rw [Matrix.conjTranspose_conjTranspose]
  ext ⟨a, b⟩ u
  simp only [Matrix.mul_apply, Matrix.of_apply, copyMatrix, mul_one]
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => h (hx.1.trans hx.2.symm)

/-- **The product of the pair algebra of the COPY algebra is the composition of matrices**: it carries
`e_(a,b) ⊗ e_(c,e)` to `δ_bc e_(a,e)`. -/
theorem pairMul_mat :
    Coord.mat (Record.NestedPair.pairMul (Coord.of I) (Coord.of I) (coordCopyCap I)) =
      Matrix.of fun (p : I × I) (q : (I × I) × (I × I)) =>
        if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then (1 : ℂ) else 0 := by
  change ((1 : Matrix I I ℂ) ⊗ₖ Coord.permMatrix (Equiv.punitProd I)) *
      ((1 : Matrix I I ℂ) ⊗ₖ (Coord.mat (coordCopyCap I) ⊗ₖ (1 : Matrix I I ℂ))) *
      ((1 : Matrix I I ℂ) ⊗ₖ Coord.permMatrix (Equiv.prodAssoc I I I).symm) *
      Coord.permMatrix (Equiv.prodAssoc I I (I × I)) = _
  rw [Coord.one_kronecker_permMatrix, Coord.one_kronecker_permMatrix, Coord.permMatrix_mul, Coord.mul_permMatrix,
    Coord.mul_permMatrix, coordCopyCap_mat]
  ext ⟨a', e'⟩ ⟨⟨a, b⟩, ⟨c, e⟩⟩
  change (1 : Matrix I I ℂ) a' a * ((if b = c then (1 : ℂ) else 0) * (1 : Matrix I I ℂ) e' e) =
    if a' = a ∧ b = c ∧ e' = e then 1 else 0
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : a' = a <;> by_cases h2 : b = c <;> by_cases h3 : e' = e <;> simp [h1, h2, h3]

omit [Fintype G] [DecidableEq G] in
/-- **The pair product on two families of columns is the composition of their matrices**: entry `((a, e), (g, h))`
is `Σ_x A_(a,x),g B_(x,e),h`. -/
theorem pairMat_mul_kronecker_apply (A B : Matrix (I × I) G ℂ) (a e : I) (g h : G) :
    (Matrix.of (fun (p : I × I) (q : (I × I) × (I × I)) =>
        if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then (1 : ℂ) else 0) * (A ⊗ₖ B)) (a, e) (g, h) =
      ∑ x, A (a, x) g * B (x, e) h := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single e]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
    · intro y _ hy
      exact Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy]
    · simp
  · intro y _ hy
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun q _ => by simp [Ne.symm hy]
  · simp

variable (P : G → Matrix I I ℂ) (r : ℕ)

/-- **The matrix of the atom columns**: column `g` is `vec P_g / √r`. -/
def atomColMat : Matrix (I × I) G ℂ := Matrix.of fun y g => ((Real.sqrt r : ℝ) : ℂ)⁻¹ * P g y.1 y.2

/-- **The map of the atom columns** `G → I ⊗ I`. -/
def atomIso : Coord.of G ⟶ Coord.of I ⊗ Coord.of I := Coord.ofMat (atomColMat P r)

variable {P r}

private theorem sqrt_ne (hr : 0 < r) : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  exact_mod_cast this.ne'

private theorem sqrt_inv_mul_sqrt_inv :
    ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ = ((r : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]

private theorem star_sqrt : star ((Real.sqrt r : ℝ) : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := Complex.conj_ofReal _

/-- **The atom columns are orthonormal**: `atomIso` is an isometry. -/
theorem atomIso_iso (herm : ∀ g, (P g).IsHermitian) (mul : ∀ g h, P g * P h = if g = h then P g else 0)
    (tr : ∀ g, (P g).trace = r) (hr : 0 < r) : atomIso P r ≫ Coord.dagger.adjoint (atomIso P r) = 𝟙 _ := by
  ext1
  change (atomColMat P r)ᴴ * atomColMat P r = (1 : Matrix G G ℂ)
  ext g h
  have e : ∀ x y, star (P g x y) = P g y x := fun x y => by
    rw [← Matrix.conjTranspose_apply, (herm g).eq]
  have t : ∑ x, ∑ y, P g y x * P h x y = (P g * P h).trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have entry : ((atomColMat P r)ᴴ * atomColMat P r) g h =
      (((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) * ∑ x, ∑ y, P g y x * P h x y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [atomColMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀, star_sqrt, e]
    ring
  rw [entry, t, mul g h, sqrt_inv_mul_sqrt_inv]
  by_cases hgh : g = h
  · subst hgh
    rw [ite_eq_left rfl, tr, Matrix.one_apply_eq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')]
  · rw [ite_eq_right hgh, Matrix.trace_zero, mul_zero, Matrix.one_apply_ne hgh]

/-- **The range projection of the atom columns**: `Σ_g r⁻¹ vec P_g vec P_gᴴ`. -/
theorem atomIso_range_mat : Coord.mat (Coord.dagger.adjoint (atomIso P r) ≫ atomIso P r) =
    Matrix.of fun (y z : I × I) => ∑ g, ((r : ℂ))⁻¹ * (P g y.1 y.2 * star (P g z.1 z.2)) := by
  change atomColMat P r * (atomColMat P r)ᴴ = _
  ext y z
  simp only [atomColMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀, star_sqrt]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sqrt_inv_mul_sqrt_inv]
  ring

/-- **The range projection of the atom columns** as a product of matrices. -/
theorem atomColMat_mul_conjTranspose : atomColMat P r * (atomColMat P r)ᴴ =
    Matrix.of fun (y z : I × I) => ∑ g, ((r : ℂ))⁻¹ * (P g y.1 y.2 * star (P g z.1 z.2)) :=
  atomIso_range_mat

/-- **The product of the pair algebra carries two atom columns to `r^{-1/2}` times their COPY product**: the
composition of the atoms is `P_g P_h = δ_gh P_g`. -/
theorem atomIso_pairMul (mul : ∀ g h, P g * P h = if g = h then P g else 0) :
    (atomIso P r ⊗ₘ atomIso P r) ≫ Record.NestedPair.pairMul (Coord.of I) (Coord.of I) (coordCopyCap I) =
      ((Real.sqrt r : ℝ) : ℂ)⁻¹ • (Coord.copyMul G ≫ atomIso P r) := by
  ext1
  change Coord.mat (Record.NestedPair.pairMul (Coord.of I) (Coord.of I) (coordCopyCap I)) *
    (atomColMat P r ⊗ₖ atomColMat P r) = _
  rw [pairMul_mat]
  change (Matrix.of fun (p : I × I) (q : (I × I) × (I × I)) =>
      if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then (1 : ℂ) else 0) * (atomColMat P r ⊗ₖ atomColMat P r) =
    ((Real.sqrt r : ℝ) : ℂ)⁻¹ • (atomColMat P r * (copyMatrix G)ᴴ)
  ext ⟨a, e⟩ ⟨g, h⟩
  have lhs : ∑ x, atomColMat P r (a, x) g * atomColMat P r (x, e) h =
      (((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) * (P g * P h) a e := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [atomColMat, Matrix.of_apply]
    ring
  rw [pairMat_mul_kronecker_apply, lhs, mul g h, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  by_cases hgh : g = h
  · subst hgh
    rw [ite_eq_left rfl, Finset.sum_eq_single g]
    · rw [Coord.copyMatrix_conjTranspose_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one]
      simp only [atomColMat, Matrix.of_apply]
      ring
    · intro k _ hk
      rw [Coord.copyMatrix_conjTranspose_apply, ite_eq_right (fun hk' => hk hk'.1.symm), mul_zero]
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  · rw [ite_eq_right hgh, Matrix.zero_apply, mul_zero]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)).symm
    rw [Coord.copyMatrix_conjTranspose_apply, ite_eq_right (fun hk => hgh (hk.1.trans hk.2.symm)), mul_zero]

/-- **The cup of the COPY algebra of `I` is `√r` times the atom column of the unit of the atoms**: `Σ_a e_a ⊗ e_a`
is the column of `1 = Σ_g P_g`. -/
theorem atomIso_cup (hr : 0 < r) (sum : ∑ g, P g = 1) :
    coordCopyCup I = ((Real.sqrt r : ℝ) : ℂ) • (Coord.state (eta G) ≫ atomIso P r) := by
  ext1
  change Coord.mat (coordCopyCup I) =
    ((Real.sqrt r : ℝ) : ℂ) • (atomColMat P r * Matrix.of fun (_ : G) (_ : PUnit) => (1 : ℂ))
  rw [coordCopyCup_mat]
  ext ⟨a, b⟩ u
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, atomColMat, mul_one, smul_eq_mul]
  have e := congrFun (congrFun sum a) b
  rw [Matrix.sum_apply, Matrix.one_apply] at e
  rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne hr), one_mul, e]

/-- **The scalars of the atom columns cancel**: `r^{-1/2} √r = 1`. -/
theorem atomScalar_mul (hr : 0 < r) : ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ) = 1 :=
  inv_mul_cancel₀ (sqrt_ne hr)

/-- **A uniform family of orthogonal atoms of a matrix `Q` of `I × I`**: hermitian orthogonal idempotents `P_g`
summing to `1`, all of trace `r > 0`, with `Q = Σ_g r⁻¹ vec P_g vec P_gᴴ` (Lemma 15.16: the code projection of a maximal
anchored expectation with multiplicity one and blocks of one size). -/
structure UniformAtoms (I : Type) [Fintype I] [DecidableEq I] (Q : Matrix (I × I) (I × I) ℂ) where
  /-- The index set of the atoms. -/
  G : Type
  [fin : Fintype G]
  [dec : DecidableEq G]
  /-- The atoms. -/
  P : G → Matrix I I ℂ
  /-- The common trace of the atoms. -/
  r : ℕ
  herm : ∀ g, (P g).IsHermitian
  mul : ∀ g h, P g * P h = if g = h then P g else 0
  tr : ∀ g, (P g).trace = r
  pos : 0 < r
  sum : ∑ g, P g = 1
  proj : Q = Matrix.of fun y z => ∑ g, (r : ℂ)⁻¹ * (P g y.1 y.2 * star (P g z.1 z.2))

attribute [instance] UniformAtoms.fin UniformAtoms.dec

/-- **Uniform atoms for other instances on the index type** (the instances are subsingletons). -/
def UniformAtoms.reinst {J : Type} {fin₁ : Fintype J} {dec₁ : DecidableEq J} {Q : Matrix (J × J) (J × J) ℂ}
    (A : @UniformAtoms J fin₁ dec₁ Q) (fin₂ : Fintype J) (dec₂ : DecidableEq J) : @UniformAtoms J fin₂ dec₂ Q :=
  @UniformAtoms.mk J fin₂ dec₂ Q (@UniformAtoms.G J fin₁ dec₁ Q A) (@UniformAtoms.fin J fin₁ dec₁ Q A)
    (@UniformAtoms.dec J fin₁ dec₁ Q A) (@UniformAtoms.P J fin₁ dec₁ Q A) (@UniformAtoms.r J fin₁ dec₁ Q A)
    (@UniformAtoms.herm J fin₁ dec₁ Q A) (fun g h => by convert @UniformAtoms.mul J fin₁ dec₁ Q A g h)
    (fun g => by convert @UniformAtoms.tr J fin₁ dec₁ Q A g) (@UniformAtoms.pos J fin₁ dec₁ Q A)
    (by convert @UniformAtoms.sum J fin₁ dec₁ Q A) (@UniformAtoms.proj J fin₁ dec₁ Q A)

namespace UniformAtoms

variable {Q : Matrix (I × I) (I × I) ℂ} (A : UniformAtoms I Q)

/-- **The isometry of the atom columns.** -/
abbrev iso : Coord.of A.G ⟶ Coord.of I ⊗ Coord.of I := atomIso A.P A.r

/-- The coordinate isomorphism of uniform orthogonal atoms is an isometry. -/
theorem iso_iso : A.iso ≫ Coord.dagger.adjoint A.iso = 𝟙 _ := atomIso_iso A.herm A.mul A.tr A.pos

/-- **`Q` is the range projection of the atom columns.** -/
theorem ofMat_eq : Coord.ofMat (X := Coord.of I ⊗ Coord.of I) (Y := Coord.of I ⊗ Coord.of I) Q =
    FrobeniusAlgebra.isoRangeE Coord.dagger A.iso := by
  ext1
  rw [Coord.mat_ofMat, FrobeniusAlgebra.isoRangeE, atomIso_range_mat]
  exact A.proj

/-- **The pair product carries two atom columns to `r^{-1/2}` times their COPY product.** -/
theorem pairMul_iso : (A.iso ⊗ₘ A.iso) ≫ Record.NestedPair.pairMul (Coord.of I) (Coord.of I) (coordCopyCap I) =
    ((Real.sqrt A.r : ℝ) : ℂ)⁻¹ • ((Coord.copyAlgebra A.G).mul ≫ A.iso) :=
  atomIso_pairMul A.mul

/-- **The COPY cup is `√r` times the atom column of the COPY unit of the atoms.** -/
theorem cup_eq : coordCopyCup I = ((Real.sqrt A.r : ℝ) : ℂ) • ((Coord.copyAlgebra A.G).unit ≫ A.iso) :=
  atomIso_cup A.pos A.sum

end UniformAtoms

/-- **The cap of the COPY product and the column of ones read as maps** is the COPY cap. -/
theorem coordCopyCap_eq_ofMat :
    Coord.ofMat (X := Coord.of I ⊗ Coord.of I) (Y := Coord.of I) (SymPlGH.CopyPartition.coordinateCopy (C := I))ᴴ ≫
      Coord.dagger.adjoint (Coord.ofMat (X := 𝟙_ Coord) (Y := Coord.of I) (onesCol I)) = coordCopyCap I := by
  rw [ofMat_coordinateCopy, ofMat_onesCol]

/-- **The cup of the column of ones and the COPY product read as maps** is the COPY cup. -/
theorem coordCopyCup_eq_ofMat :
    Coord.ofMat (X := 𝟙_ Coord) (Y := Coord.of I) (onesCol I) ≫ Coord.dagger.adjoint
      (Coord.ofMat (X := Coord.of I ⊗ Coord.of I) (Y := Coord.of I) (SymPlGH.CopyPartition.coordinateCopy (C := I))ᴴ) =
      coordCopyCup I := by
  rw [ofMat_coordinateCopy, ofMat_onesCol]

end SymPlGH.Evaluation.Odd.Fine
