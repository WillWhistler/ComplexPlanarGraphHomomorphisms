module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPointReads
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedTensor
public import SymPlGH.Evaluation.Odd.Opened.Cable
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLift
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The bundle of a code of the words of the cell at every point pair (Lemma 15.17)

Lemma 15.17 (the bundle of a lift, the ordinary Hilbert space underlying it as a bimodule; the bundle of a lifted
maximal code), Section 13 (the tensor rule of opened maps).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The realization of a code of words -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

without_info_trees
variable {D : ChainData d act} {L : Type} (A : Realized D L)

section Code

without_info_trees
variable {Z : FreeMonoidalCategory L}

/-- **The realized product**: the realization of a product of a word, after the append isomorphism. -/
abbrev rmul (mu : aread A.obj Z ⊗ aread A.obj Z ⟶ aread A.obj Z) :
    D.wordObj (A.rword Z) ⊗ D.wordObj (A.rword Z) ⟶ D.wordObj (A.rword Z) :=
  (D.appendIso (A.rword Z) (A.rword Z)).inv ≫ A.realize (U := Z.tensor Z) (V := Z) mu

/-- The realized product in terms of the inclusions of the realization. -/
theorem rmul_eq (mu : aread A.obj Z ⊗ aread A.obj Z ⟶ aread A.obj Z) :
    A.rmul mu = (d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ≫ mu ≫ A.rincl Z := by
  show (D.appendIso (A.rword Z) (A.rword Z)).inv ≫ d.adjoint ((A.rincl Z ⊗ₘ A.rincl Z) ≫
    (D.appendIso (A.rword Z) (A.rword Z)).inv) ≫ mu ≫ A.rincl Z = _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc,
    Iso.inv_hom_id_assoc]

end Code

section Laws

without_info_trees
variable {Z : FreeMonoidalCategory L} {e : aread A.obj Z ⟶ aread A.obj Z}
  {mu : aread A.obj Z ⊗ aread A.obj Z ⟶ aread A.obj Z} {u : 𝟙_ C ⟶ aread A.obj Z}

/-- The realized unit: the realization of a unit of a word. -/
abbrev runit (u : 𝟙_ C ⟶ aread A.obj Z) : D.wordObj [] ⟶ D.wordObj (A.rword Z) :=
  A.realize (U := FreeMonoidalCategory.unit) (V := Z) u

/-- **The Gram of the realized unit is the Gram of the unit.** -/
theorem runit_gram {c : ℂ} (h : u ≫ d.adjoint u = c • 𝟙 _) :
    A.runit u ≫ d.adjoint (A.runit u) = c • 𝟙 _ := by
  show (d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ A.rincl Z) ≫ d.adjoint (d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ A.rincl Z) = c • 𝟙 (𝟙_ C)
  rw [d.adjoint_id, Category.id_comp, adjoint_comp', Category.assoc, reassoc_of% (A.rincl_iso Z)]
  exact h

/-- The realization of a map is its compression by the inclusions of the ranges. -/
theorem realize_eq {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) :
    A.realize g = d.adjoint (A.rincl U) ≫ g ≫ A.rincl V := rfl

/-- The realization of an idempotent is idempotent. -/
theorem rcode_idem (h : e ≫ e = e) : A.realize e ≫ A.realize e = A.realize e := by
  simp only [realize_eq, Category.assoc, reassoc_of% (A.rincl_iso Z)]
  rw [reassoc_of% h]

/-- The realization of a self-adjoint map is self-adjoint. -/
theorem rcode_adj (h : d.adjoint e = e) : d.adjoint (A.realize e) = A.realize e := by
  rw [realize_eq, adjoint_comp', adjoint_comp', adjoint_adjoint', h, Category.assoc]

/-- If the multiplication absorbs the projection `e` on its output, so does the realized
    multiplication with the realized projection. -/
theorem rcode_mul_proj (h : mu ≫ e = mu) : A.rmul mu ≫ A.realize e = A.rmul mu := by
  rw [rmul_eq, realize_eq]
  simp only [Category.assoc, reassoc_of% (A.rincl_iso Z)]
  rw [reassoc_of% h]

/-- The realized multiplication absorbs the tensor square of the realized projection. -/
theorem rcode_tensor_mul (h : (e ⊗ₘ e) ≫ mu = mu) :
    (A.realize e ⊗ₘ A.realize e) ≫ A.rmul mu = A.rmul mu := by
  rw [rmul_eq, realize_eq, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, A.rincl_iso, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h]

/-- The realized unit absorbs the realized projection. -/
theorem rcode_unit_proj (h : u ≫ e = u) : A.runit u ≫ A.realize e = A.runit u := by
  show (d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ A.rincl Z) ≫ (d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z) =
    d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ A.rincl Z
  rw [d.adjoint_id]
  simp only [Category.id_comp, Category.assoc, reassoc_of% (A.rincl_iso Z)]
  rw [reassoc_of% h]

/-- The realized multiplication is associative. -/
theorem rcode_mul_assoc (h : (mu ⊗ₘ e) ≫ mu = (α_ _ _ _).hom ≫ (e ⊗ₘ mu) ≫ mu) :
    (A.rmul mu ⊗ₘ A.realize e) ≫ A.rmul mu =
      (α_ (D.wordObj (A.rword Z)) (D.wordObj (A.rword Z)) (D.wordObj (A.rword Z))).hom ≫
        (A.realize e ⊗ₘ A.rmul mu) ≫ A.rmul mu := by
  rw [rmul_eq, realize_eq]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, A.rincl_iso, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h, associator_naturality_assoc,
    ← tensorHom_comp_tensorHom_assoc]

/-- The realized unit is a left unit. -/
theorem rcode_unit_mul (h : (λ_ (aread A.obj Z)).inv ≫ (u ⊗ₘ e) ≫ mu = e) :
    (λ_ (D.wordObj (A.rword Z))).inv ≫ (A.runit u ⊗ₘ A.realize e) ≫ A.rmul mu = A.realize e := by
  rw [rmul_eq]
  show (λ_ (D.wordObj (A.rword Z))).inv ≫ ((d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ A.rincl Z) ⊗ₘ
      (d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z)) ≫ (d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ≫ mu ≫
        A.rincl Z = d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z
  rw [d.adjoint_id, Category.id_comp, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, A.rincl_iso, Category.comp_id]
  rw [show u ⊗ₘ (d.adjoint (A.rincl Z) ≫ e) = (𝟙 _ ⊗ₘ d.adjoint (A.rincl Z)) ≫ (u ⊗ₘ e) by
      rw [tensorHom_comp_tensorHom, Category.id_comp], id_tensorHom, Category.assoc,
    ← leftUnitor_inv_naturality_assoc, reassoc_of% h]

/-- The realized unit is a right unit. -/
theorem rcode_mul_unit (h : (ρ_ (aread A.obj Z)).inv ≫ (e ⊗ₘ u) ≫ mu = e) :
    (ρ_ (D.wordObj (A.rword Z))).inv ≫ (A.realize e ⊗ₘ A.runit u) ≫ A.rmul mu = A.realize e := by
  rw [rmul_eq]
  show (ρ_ (D.wordObj (A.rword Z))).inv ≫ ((d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z) ⊗ₘ
      (d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ A.rincl Z)) ≫ (d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ≫ mu ≫
        A.rincl Z = d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z
  rw [d.adjoint_id, Category.id_comp, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, A.rincl_iso, Category.comp_id]
  rw [show (d.adjoint (A.rincl Z) ≫ e) ⊗ₘ u = (d.adjoint (A.rincl Z) ⊗ₘ 𝟙 _) ≫ (e ⊗ₘ u) by
      rw [tensorHom_comp_tensorHom, Category.id_comp], tensorHom_id, Category.assoc,
    ← rightUnitor_inv_naturality_assoc, reassoc_of% h]

/-- The realized multiplication is special with the same constant. -/
theorem rcode_special {c : ℂ} (h : d.adjoint mu ≫ mu = c • e) :
    d.adjoint (A.rmul mu) ≫ A.rmul mu = c • A.realize e := by
  rw [rmul_eq, adjoint_comp', adjoint_comp', SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_adjoint',
    realize_eq]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, A.rincl_iso, id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc (d.adjoint mu), h, Linear.smul_comp, Linear.comp_smul]

/-- The realized multiplication satisfies the Frobenius law. -/
theorem rcode_frobenius (h : (e ⊗ₘ d.adjoint mu) ≫ (α_ _ _ _).inv ≫ (mu ⊗ₘ e) = mu ≫ d.adjoint mu) :
    (A.realize e ⊗ₘ d.adjoint (A.rmul mu)) ≫
        (α_ (D.wordObj (A.rword Z)) (D.wordObj (A.rword Z)) (D.wordObj (A.rword Z))).inv ≫
        (A.rmul mu ⊗ₘ A.realize e) =
      A.rmul mu ≫ d.adjoint (A.rmul mu) := by
  rw [rmul_eq, adjoint_comp', adjoint_comp', SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_adjoint',
    realize_eq]
  have e1 : (d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z) ⊗ₘ ((d.adjoint (A.rincl Z) ≫ d.adjoint mu) ≫
      (A.rincl Z ⊗ₘ A.rincl Z)) = (d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ≫
        (e ⊗ₘ d.adjoint mu) ≫ (A.rincl Z ⊗ₘ (A.rincl Z ⊗ₘ A.rincl Z)) := by
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  have e2 : ((d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ≫ mu ≫ A.rincl Z) ⊗ₘ
      (d.adjoint (A.rincl Z) ≫ e ≫ A.rincl Z) = ((d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ⊗ₘ
        d.adjoint (A.rincl Z)) ≫ (mu ⊗ₘ e) ≫ (A.rincl Z ⊗ₘ A.rincl Z) := by
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  have hmid : (A.rincl Z ⊗ₘ (A.rincl Z ⊗ₘ A.rincl Z)) ≫ (α_ _ _ _).inv ≫
      ((d.adjoint (A.rincl Z) ⊗ₘ d.adjoint (A.rincl Z)) ⊗ₘ d.adjoint (A.rincl Z)) = (α_ _ _ _).inv := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, A.rincl_iso,
      id_tensorHom_id, id_tensorHom_id, Category.comp_id]
  rw [e1, e2]
  simp only [Category.assoc]
  rw [reassoc_of% hmid, reassoc_of% h]
  simp only [reassoc_of% (A.rincl_iso Z)]

end Laws

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha


/-! ### The code of the centre for a scaled product and unit -/

namespace SymPlGH.Evaluation.Odd.Structure.VacuumPassage

open CategoryTheory MonoidalCategory

universe u' v'

without_info_trees
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} (V : VacuumPassage D)
  (dB : ℕ) (hdB : 0 < dB) (hZ : D.adjoint V.regular.loopProj = V.regular.loopProj)
  (hcol : D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul = ((dB : ℂ))⁻¹ • 𝟙 V.obj)

/-- A product of the vacuum between the centre projections: `(Z ⊗ Z) m₀ Z`. -/
abbrev centreMul₀ (m₀ : V.obj ⊗ V.obj ⟶ V.obj) : V.obj ⊗ V.obj ⟶ V.obj :=
  (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ m₀ ≫ V.regular.loopProj

/-- The product of the code of the centre for a product scaled by `k`: `√d_B k` times the unscaled product between the
centre projections. -/
theorem centreCode_mul_scaled {k : ℂ} {m₀ : V.obj ⊗ V.obj ⟶ V.obj} (hm : V.mul = k • m₀) :
    (V.centreCode dB hdB hZ hcol).mul = (((Real.sqrt dB : ℝ) : ℂ) * k) • V.centreMul₀ m₀ := by
  rw [centreCode_mul, hm, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The unit of the code of the centre for a unit scaled by `k`: `k / √d_B` times the unscaled unit. -/
theorem centreCode_unit_scaled {k : ℂ} {u₀ : 𝟙_ C ⟶ V.obj} (hu : V.unit = k • u₀) :
    (V.centreCode dB hdB hZ hcol).unit = ((((Real.sqrt dB : ℝ) : ℂ))⁻¹ * k) • u₀ := by
  rw [centreCode_unit, hu, smul_smul]

end SymPlGH.Evaluation.Odd.Structure.VacuumPassage

/-! ### The relative unit of the reads of a bundle -/

namespace SymPlGH.Evaluation.Odd.Codes.BundleCodeReads

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (unitColumn)
open scoped Kronecker

without_info_trees
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- **The relative unit of the reads** (Lemma 15.17): at each point `x` of `K`, the column of the unit read at `x`,
scaled by `b`. -/
def rel (b : ℂ) : Matrix (X × Y) X ℂ := b • R.U.submatrix id (fun x => (x, ()))

/-- The column `colA`, multiplied by the left multiplication by the point `t`, is the indicator
    column of `t`. -/
theorem colA_point (t : X) :
    (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * colA X =
      Matrix.of fun (p : X × Unit) (_ : Unit) => if p.1 = t then (1 : ℂ) else 0 := by
  ext ⟨a, ⟨⟩⟩ ⟨⟩
  simp [leftMulR_copyReg, Matrix.mul_apply, kroneckerMap_apply, diagonal_apply, Pi.single_apply,
    Fintype.sum_prod_type]

/-- **The unit read at a point is the unit cut by the left multiplication by the point.** -/
theorem U_point (t : X) : R.U.submatrix id (fun _ : Unit => (t, ())) =
    (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.η₀ := by
  rw [η₀, ← Matrix.mul_assoc, ← R.U_left t, Matrix.mul_assoc, colA_point]
  ext h ⟨⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- The relative unit placed against the unit column of `K` is the unit of the bundle. -/
theorem rel_unit (b : ℂ) : R.rel b * unitColumn X = b • R.η₀ := by
  ext h ⟨⟩
  simp [rel, η₀, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]

/-- **The product before scaling is left linear over `K` in its first input.** -/
theorem m_left (t : X) : R.m * ((leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ
      (1 : Matrix (X × Y) (X × Y) ℂ)) = (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.m := by
  rw [m, J, Matrix.mul_assoc, jt_left (copyReg X) copyReg_assoc R.PT R.T_passLeft, ← Matrix.mul_assoc, R.M_left t,
    Matrix.mul_assoc]

/-- Inserting a left unit coordinate commutes with `A ⊗ η`. -/
theorem insertLeftUnit_kron_mul {Z : Type} [Fintype Z] [DecidableEq Z] (A : Matrix Z Z ℂ) (η : Matrix Z Unit ℂ) :
    insertLeftUnit (A * η) = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * insertLeftUnit η := by
  ext ⟨z, z'⟩ w
  simp only [insertLeftUnit, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, id]
  by_cases h : z' = w
  · subst h
    simp
  · simp [h]

/-- **The left multiplication by the image of a point is the projection cut by the point** (Lemma 15.17): with
`a b = 1`, the product scaled by `a` applied to the relative unit at `t` is the left multiplication by `t` on the
projection. -/
theorem rel_leftMul {a b : ℂ} (hab : a * b = 1) (t : X) :
    frobeniusLeftAction (a • R.m) (Matrix.of fun h (_ : Unit) => R.rel b h t) =
      (leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.E := by
  have hcol : (Matrix.of fun h (_ : Unit) => R.rel b h t) =
      b • ((leftMulR (copyReg X) (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.η₀) := by
    rw [← R.U_point t]
    ext h ⟨⟩
    simp [rel]
  rw [frobeniusLeftAction, hcol, SymPlGH.CopyPartition.insertLeftUnit_smul, insertLeftUnit_kron_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hab, one_smul, ← Matrix.mul_assoc, R.m_left t, Matrix.mul_assoc, R.m_unitLeft]

/-! The same laws with the left multiplications of the COPY algebra written as diagonal point projections. -/

/-- For `a * b = 1`, the left action of `a • m` on the column of `rel b` at `t` is `(e_t ⊗ 1) E`,
    with `e_t` the diagonal projection at `t`. -/
theorem rel_leftMul_diag {a b : ℂ} (hab : a * b = 1) (t : X) :
    frobeniusLeftAction (a • R.m) (Matrix.of fun h (_ : Unit) => R.rel b h t) =
      (diagonal (Pi.single t (1 : ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.E := by
  simpa only [leftMulR_copyReg] using R.rel_leftMul hab t

end SymPlGH.Evaluation.Odd.Codes.BundleCodeReads

/-! ### Reference passages and the COPY algebra -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Passages

without_info_trees
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A magic array is natural for the COPY product** (Lemma 13.19, the product law), in the index form of
`passLeft_of_passMul`. -/
theorem copyReg_passMul {c : Matrix (Y × X) (X × Y) ℂ} (hc : CheckerboardBlockProjections c) :
    ∀ y' v x y y'', ∑ t, c (y', v) (t, y) * (copyReg X).mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * (copyReg X).mul v (t, s) := by
  intro y' v x y y''
  have hrow := congrFun (congrFun (hc.rowProduct v x y'') y') y
  rw [Matrix.mul_apply] at hrow
  have lhs : (∑ t, c (y', v) (t, y) * (copyReg X).mul t (x, y'')) = if x = y'' then c (y', v) (x, y) else 0 := by
    rw [Finset.sum_eq_single x]
    · rw [copyReg_mul_apply]
      by_cases h : x = y''
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro t _ ht
      rw [copyReg_mul_apply, ite_eq_right (fun e => ht e.1.symm), mul_zero]
    · simp
  have rhs : (∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * (copyReg X).mul v (t, s)) =
      ∑ y₁, c (y', v) (x, y₁) * c (y₁, v) (y'', y) := by
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single v]
      · rw [copyReg_mul_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one, mul_comm]
      · intro t _ ht
        rw [copyReg_mul_apply, ite_eq_right (fun e => ht e.1), mul_zero]
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [copyReg_mul_apply, ite_eq_right (fun e => hs e.2), mul_zero]
    · simp
  rw [lhs, rhs]
  simp only [passageBlock] at hrow
  rw [hrow]
  by_cases h : x = y''
  · subst h; simp [passageBlock]
  · simp [h]

/-- **A unitary magic passage passes the left multiplications of the COPY algebra.** -/
theorem unitaryPass_passLeft {c : Matrix (Y × X) (X × Y) ℂ} (hc : CheckerboardBlockProjections c)
    (h : c * cᴴ = 1) (h' : cᴴ * c = 1) : (unitaryPass c h h').PassLeft (copyReg X) :=
  passLeft_of_passMul _ _ (copyReg_passMul hc)

/-- The right action through a reference passage depends only on the passage. -/
theorem passRightAct_congr {P Q : RefPassage X Y ℂ} (h : P.c = Q.c) (z : X → ℂ) :
    passRightAct (copyReg X) P z = passRightAct (copyReg X) Q z := by
  have e : P.cinv = Q.cinv := by
    calc P.cinv = P.cinv * (Q.c * Q.cinv) := by rw [Q.c_cinv, Matrix.mul_one]
      _ = (P.cinv * P.c) * Q.cinv := by rw [h, Matrix.mul_assoc]
      _ = Q.cinv := by rw [P.cinv_c, Matrix.one_mul]
  unfold passRightAct
  rw [h, e]

/-- The right action through a unitary passage. -/
theorem passRightAct_unitaryPass (c : Matrix (Y × X) (X × Y) ℂ) (h : c * cᴴ = 1) (h' : cᴴ * c = 1) (z : X → ℂ) :
    passRightAct (copyReg X) (unitaryPass c h h') z = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.diagonal z) * c := by
  unfold passRightAct
  rw [rightMulR_copyReg]
  rfl

end Passages


/-! ### The reads at every point pair of a code of the words of the cell -/

section Cell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

without_info_trees
open scoped RNatCell.Notation.Rng
without_info_trees
open scoped Notation.EW_2
without_info_trees
open scoped RNatCell.Notation.EActC
without_info_trees
open scoped RNatCell.Notation.EDagC
without_info_trees
open scoped RNatCell.Notation.CR_2
without_info_trees
open scoped RNatCell.Notation.BW
without_info_trees
open scoped RNatCell.Notation.YB_4
without_info_trees
open scoped RNatCell.Notation.TUP
without_info_trees
open scoped RNatCell.Notation.PT

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
  (shoreFine M xfer (rightFine M xfer)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => cellPointPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))










include l₀ hl₀ r₀ hr₀ in
/-- The blocks of the crossing of the outer frame at the last two slots are the identity: `1` at `e
    = i` and `0` otherwise. -/
theorem cell_outer_cross_lit (e i : S.outer.X (Fine.lastTwo O.sort 1)) :
    passageBlock (S.outer.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i = if e = i then 1 else 0 :=
  outer_cross_block (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) e i

/-- The passage of the frame of the last two slots past the base word of a word is unitary. -/
theorem cellPointT_unitary (X : EW) : (PT) X * ((PT) X)ᴴ = 1 ∧ ((PT) X)ᴴ * (PT) X = 1 :=
  CodeFamily.cablePass_unitary _ fun i => (wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
    (shoreFine M xfer (rightFine M xfer))) ((BW) X)).magic (Fine.lastTwo O.sort i)


include l₀ hl₀ r₀ hr₀ in
/-- **The passage of the frame of the last two slots past a base word is a magic array** (for
Lemma 15.17): the passages of
the two outer codes are magic and their blocks commute (Section 15). -/
theorem cellPointT_magic (X : EW) : CheckerboardBlockProjections ((PT) X) := by
  have hne := cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀
  have key : ∀ s t : Bool, s ≠ t → ∀ (a c : S.outer.X s) (a' c' : S.outer.X t),
      passageBlock (((WC) ((BW) X)).pass s) a c * passageBlock (((WC) ((BW) X)).pass t) a' c' =
        passageBlock (((WC) ((BW) X)).pass t) a' c' * passageBlock (((WC) ((BW) X)).pass s) a c := by
    intro s t hst
    cases s <;> cases t
    · exact absurd rfl hst
    · exact outer_blocks_commute _
    · intro a c a' c'
      exact (outer_blocks_commute _ a' c' a c).symm
    · exact absurd rfl hst
  refine Opened.cablePass_magic _ (fun i => ((WC) ((BW) X)).magic _) ?_
  intro i j hij a c a' c'
  have hij' : Fine.lastTwo O.sort i ≠ Fine.lastTwo O.sort j := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hne
    · exact fun h => hne h.symm
    · exact absurd rfl hij
  exact key _ _ hij' a c a' c'

/-- **The reading at the cell of an actual map commutes with the left multiplications of the frame of the last two
slots**, the COPY algebra of the tuples. -/
theorem cellRead_frameLeft {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual) (t : TUP) :
    (CR) g * (leftMulR (copyReg (TUP)) (Pi.single t 1) ⊗ₖ
        (1 : Matrix (wordTy (YB) ((BW) u)) (wordTy (YB) ((BW) u)) ℂ)) =
      (leftMulR (copyReg (TUP)) (Pi.single t 1) ⊗ₖ (1 : Matrix (wordTy (YB) ((BW) w)) (wordTy (YB) ((BW) w)) ℂ)) *
        (CR) g := by
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have h := Fine.PairReads.left (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀)
    (Fine.pairReads_pairRead hφ) (Matrix.of fun τ (_ : Unit) => (Pi.single t (1 : ℂ) : TUP → ℂ) τ)
  rw [frobeniusLeftAction_frameMul_two _ (cell_outer_cross_lit M O l₀ hl₀ r₀ hr₀)] at h
  simp only [Matrix.of_apply] at h
  rw [leftMulR_copyReg]
  exact h

/-- **The passage of the frame of the last two slots past the base word of a word**, a unitary reference passage. -/
abbrev cellPointPass (X : EW) : RefPassage (TUP) (wordTy (YB) ((BW) X)) ℂ :=
  unitaryPass ((PT) X) (cellPointT_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw X).1 (cellPointT_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw X).2

/-- **The reading at the cell of an actual map commutes with the right actions of the frame of the last two slots**
through the passages of the base words. -/
theorem cellRead_frameRight {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual) (z : TUP → ℂ) :
    (CR) g * passRightAct (copyReg (TUP)) ((PP) u) z = passRightAct (copyReg (TUP)) ((PP) w) z * (CR) g := by
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have h := Fine.PairReads.right' (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀)
    (Fine.pairReads_pairRead hφ) (Matrix.of fun τ (_ : Unit) => z τ)
  rw [frobeniusRightAction_frameMul_two _ (cell_outer_cross_lit M O l₀ hl₀ r₀ hr₀)] at h
  simp only [Matrix.of_apply] at h
  rw [passRightAct_unitaryPass, passRightAct_unitaryPass]
  exact h


/-- **The cable of the passages of the frame past two words is its passage past their product** (Lemma 13.19). -/
theorem cellPointPass_cable (u v : EW) : (((PP) u).cable ((PP) v)).c = (PT) (u ⊗ v) := by
  ext ⟨⟨y, y'⟩, τ⟩ ⟨τ', z, z'⟩
  rw [RefPassage.cable_c_apply]
  have h := congrFun (congrFun (CodeFamily.passageBlock_framePassage_tensor ((WC) ((BW) u)) ((WC) ((BW) v)) τ τ')
    (y, y')) (z, z')
  simp only [passageBlock, Matrix.sum_apply, kroneckerMap_apply] at h
  exact h.symm

/-- **The passage of the frame past the empty word is the trivial passage.** -/
theorem cellPointPass_unit : ((PP) (𝟙_ (EW))).c = (RefPassage.trivial (TUP) ℂ).c := by
  ext ⟨a, τ⟩ ⟨τ', b⟩
  change Unit at a b
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  show Opened.cableBlocks (fun i => coordinateCodeExchange (D := S.outer.X (Fine.lastTwo O.sort i)) (X := Unit))
    τ τ' () () = if τ = τ' then 1 else 0
  simp only [Opened.cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
    coordinateCodeExchange_block]
  have hτ : τ = τ' ↔ τ 0 = τ' 0 ∧ τ 1 = τ' 1 := ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ =>
    funext fun i => by fin_cases i <;> assumption⟩
  by_cases h0 : τ 0 = τ' 0 <;> by_cases h1 : τ 1 = τ' 1 <;> simp [h0, h1, hτ]


/-- **The reads at every point pair of a code of the words of the cell** (Lemma 15.17): for a projection `e`,
a product `μ` and a unit `u` of a word with the laws of a range passage cut on the passive legs and the special law
with the scalar `s`, their readings at the tuples of the last two slots with the passage of the frame of those slots
past the base word, a bundle of a code over the COPY algebra of the tuples. -/
noncomputable def cellBundleReadsOf (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X}
    {u : 𝟙_ (EW) ⟶ X} (s : ℂ) (he : e ∈ (EActC).actual) (hmu : mu ∈ (EActC).actual) (hu : u ∈ (EActC).actual)
    (e_idem : e ≫ e = e) (e_adj : (EDagC).adjoint e = e) (mul_proj : mu ≫ e = mu)
    (tensor_mul : (e ⊗ₘ e) ≫ mu = mu) (unit_proj : u ≫ e = u)
    (mul_assoc : (mu ⊗ₘ e) ≫ mu = (α_ X X X).hom ≫ (e ⊗ₘ mu) ≫ mu)
    (unit_mul : (λ_ X).inv ≫ (u ⊗ₘ e) ≫ mu = e) (mul_unit : (ρ_ X).inv ≫ (e ⊗ₘ u) ≫ mu = e)
    (special : (EDagC).adjoint mu ≫ mu = s • e)
    (frobenius : (e ⊗ₘ (EDagC).adjoint mu) ≫ (α_ X X X).inv ≫ (mu ⊗ₘ e) = mu ≫ (EDagC).adjoint mu) :
    BundleCodeReads (TUP) (wordTy (YB) ((BW) X)) where
  E := (CR) e
  M := (CR) mu
  U := (CR) u
  T := (PT) X
  s := s
  T_unitary := (cellPointT_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw X).1
  T_unitary' := (cellPointT_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw X).2
  T_passLeft := unitaryPass_passLeft (cellPointT_magic M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw X) _ _
  E_idem := cellPoint_E_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he e_idem
  E_adj := cellPoint_E_adj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    he e_adj
  mul_proj := cellPoint_mul_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu mul_proj
  tensor_mul := cellPoint_tensor_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he hmu tensor_mul
  unit_proj := cellPoint_unit_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hu unit_proj
  mul_assoc := cellPoint_mul_assoc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu mul_assoc
  unit_mul := cellPoint_unit_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu hu unit_mul
  mul_unit := cellPoint_mul_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu hu mul_unit
  special := cellPoint_special M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he hmu special
  frobenius := cellPoint_frobenius M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu frobenius
  E_left := fun t => cellRead_frameLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw he t
  E_right := fun z => cellRead_frameRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw he z
  M_left := fun t => cellRead_frameLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hmu t
  U_left := fun t => cellRead_frameLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hu t
  M_right z := by
    have h := cellRead_frameRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw hmu z
    rw [passRightAct_congr (P := ((PP) X).cable ((PP) X)) (Q := (PP) (X ⊗ X))
      (cellPointPass_cable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X
        X)]
    exact h
  U_right z := by
    have h := cellRead_frameRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw hu z
    rw [passRightAct_congr (P := (PP) (𝟙_ (EW))) (Q := RefPassage.trivial (TUP) ℂ)
      (cellPointPass_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)]
      at h
    exact h

/-- **The reading of the identity of the empty word is the identity.** -/
theorem cellRead_id_unit (h_vv : V * Vᴴ = 1) : (CR) (𝟙 (𝟙_ (EW))) = 1 := by
  have e : ReadWords.extHom (fun a => ((Rng) a).j) (𝟙 (𝟙_ (EW))) = 𝟙 _ := by
    apply InducedCategory.hom_ext
    change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_id, Category.id_comp,
      Category.id_comp]
  unfold cellRead
  rw [e]
  exact Fine.pairRead_id (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv _

/-- **The Gram of the reading of a map from the empty word**: an actual `u` with `u u† = c • 1` reads with
`(CR u)ᴴ (CR u) = c • 1`. -/
theorem cellRead_gram_unit (h_vv : V * Vᴴ = 1) {X : EW} {u : 𝟙_ (EW) ⟶ X} (hu : u ∈ (EActC).actual)
    {c : ℂ} (h : u ≫ (EDagC).adjoint u = c • 𝟙 _) : ((CR) u)ᴴ * (CR) u = c • 1 := by
  have hua := (EActC).adjoint_mem hu
  have hc : c • 𝟙 (𝟙_ (EW)) ∈ (EActC).actual := h ▸ (EActC).comp_mem hu hua
  rw [← cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv hu,
    ← cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv hu hua, h,
    cellRead_smul_of_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv ((EActC).id_mem _) hc,
    cellRead_id_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv]

end Cell



/-! ### The scales of the code of the centre of the cell -/

section CentreScales

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

without_info_trees
open scoped Notation.ExtC
without_info_trees
open scoped RNatCell.Notation.Corec
without_info_trees
open scoped RNatCell.Notation.EDagC
without_info_trees
open scoped Notation.Lifts_cellJ
without_info_trees
open scoped Notation.UReal_cellJ
without_info_trees
open scoped Notation.Fix_cellJ
without_info_trees
open scoped Notation.Hut_cellJ
without_info_trees
open scoped Notation.Vac
without_info_trees
open scoped RNatCell.Notation.LObj
without_info_trees
open scoped RNatCell.Notation.AW_3
without_info_trees
open scoped Notation.Strand_2
without_info_trees
open scoped RNatCell.Notation.BraidedN
without_info_trees
open scoped RNatCell.Notation.HostN
without_info_trees
open scoped RNatCell.Notation.HostR
without_info_trees
open scoped Notation.CentreN
without_info_trees
open scoped RNatCell.Notation.CentresOne
without_info_trees
open scoped Notation.CentreL
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))



















/-- The scale of the product of the code of the centre: `√d_B` times the scales of the products of the two vacua. -/
noncomputable def cellCentreScaleA : ℂ :=
  ((Real.sqrt (CentresOne).dB : ℝ) : ℂ) * (RangeClosure.k ((Vac) true).s * RangeClosure.k ((Vac) false).s)

/-- The scale of the unit of the code of the centre: `√d_B⁻¹` times the scales of the units of the two vacua. -/
noncomputable def cellCentreScaleB : ℂ :=
  (((Real.sqrt (CentresOne).dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s)

/-- **The unit of the code of the centre is a multiple of the unscaled unit of the host.** -/
theorem cellCentreLift_unit_eq : (CentreL).unit = cellCentreScaleB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    vacLaw symm •
    Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm :=
  VacuumPassage.centreCode_unit_scaled (HostN) (CentresOne).dB (CentresOne).dB_pos (CentresOne).centre_adjoint_one
    (CentresOne).column_one (Detectors.Alpha.liftHost_unit_eq (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm)

/-- The two scales of the code of the centre multiply to one. -/
theorem cellCentreScale_ab : cellCentreScaleA M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw vacLaw symm * cellCentreScaleB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm = 1 := by
  have ht : 0 < ((Vac) true).s := by
    change (0 : ℝ) < (((cellVacScale M d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d true))
  have hf : 0 < ((Vac) false).s := by
    change (0 : ℝ) < (((cellVacScale M d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  have h3 := VacuumPassage.sqrt_scale_ne (CentresOne).dB (CentresOne).dB_pos
  unfold cellCentreScaleA cellCentreScaleB
  calc ((Real.sqrt (CentresOne).dB : ℝ) : ℂ) * (RangeClosure.k ((Vac) true).s * RangeClosure.k ((Vac) false).s) *
        ((((Real.sqrt (CentresOne).dB : ℝ) : ℂ))⁻¹ *
          (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s))
      = (((Real.sqrt (CentresOne).dB : ℝ) : ℂ) * (((Real.sqrt (CentresOne).dB : ℝ) : ℂ))⁻¹) *
          ((RangeClosure.k ((Vac) true).s * RangeClosure.k' ((Vac) true).s) *
            (RangeClosure.k ((Vac) false).s * RangeClosure.k' ((Vac) false).s)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ h3, h1, h2, one_mul, one_mul]


/-- The product of the host of the cell is a multiple of its unscaled product. -/
theorem cellHost_mul_eq : (HostN).mul = (RangeClosure.k ((Vac) true).s * RangeClosure.k ((Vac) false).s) •
    Detectors.Alpha.liftHostMul₀ (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm :=
  Detectors.Alpha.liftHost_mul_eq (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm

/-- **The unscaled product of the code of the centre is actual**: the product of the host between the centre
projections, both actual. -/
theorem cellCentreLiftMul₀_actual : ((HostN).centreMul₀ (Detectors.Alpha.liftHostMul₀ (D := ExtC) (S := (ExtC).side)
    (side := id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts)
    (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm)).hom ∈
    (cellEAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).actual := by
  have hL := cellLastCentreN_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw vacLaw symm
  have hm := Detectors.Alpha.liftHostMul₀_actual (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm
  exact (Detectors.Alpha.aWordsAct _ _).comp_mem (Detectors.Alpha.actual_tensorHom _ hL hL)
    ((Detectors.Alpha.aWordsAct _ _).comp_mem hm hL)

/-- **The projection of the code of the centre is actual**: it is the centre projection of the host cut by the
identity. -/
theorem cellCentreLiftE_actual : (CentreL).e.hom ∈
    (cellEAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).actual :=
  Detectors.Alpha.liftCutCentre_actual (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
    ((Detectors.Alpha.aWordsAct _ _).id_mem _)
    (cellLoopProj_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)

/-- **The unscaled unit of the host has the Gram `|S| |T|`**, the product of the Grams of the units of the two
probes. -/
theorem cellHostUnit₀_gram : (Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract)
    (Fix) (Hut) vacLaw (Vac) symm).hom ≫ (EDagC).adjoint (Detectors.Alpha.liftHostUnit₀ (D := ExtC)
    (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts)
    (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm).hom =
    ((cellVacSupport M true : ℂ) * (cellVacSupport M false : ℂ)) • 𝟙 _ :=
  congrArg InducedCategory.Hom.hom (Detectors.Alpha.liftHostUnit₀_gram (D := ExtC) (S := (ExtC).side)
    (side := id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts)
    (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
    (cellProbeUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellProbeUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false))

end CentreScales

/-! ### At the cell of a support pair -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

without_info_trees
open scoped Notation.LObjY
without_info_trees
open scoped Notation.EActY
without_info_trees
open scoped Notation.EDagY
without_info_trees
open scoped Notation.ExtCY_2
without_info_trees
open scoped Notation.AlphY
without_info_trees
open scoped Notation.CBaseY
without_info_trees
open scoped Notation.YB
without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.CentreY

without_info_trees
open scoped Notation.CentresOneY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)









/-- **The reads at every point pair of a code of a word over the alphabet of the cell** (Lemma 15.17): for a
projection `e`, a product `μ` and a unit `u` of a word with the laws of a range passage cut on the passive legs and the
special law with the scalar `s`, their realizations in the words in `W` and `Wᵛ` read at the tuples of the last two
slots, with the passage of the frame of those slots past the base word. -/
noncomputable def cellBundleReadsOfMaps {Z : Detectors.Alpha.AWords (LObjY)} {e : Z ⟶ Z} {mu : Z ⊗ Z ⟶ Z}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Z} (s : ℂ) (he : e.hom ∈ (EActY).actual)
    (hmu : mu.hom ∈ (EActY).actual) (hu : u.hom ∈ (EActY).actual) (e_idem : e ≫ e = e)
    (e_adj : (AWY).adjoint e = e) (mul_proj : mu ≫ e = mu) (tensor_mul : (e ⊗ₘ e) ≫ mu = mu)
    (unit_proj : u ≫ e = u) (mul_assoc : (mu ⊗ₘ e) ≫ mu = (α_ Z Z Z).hom ≫ (e ⊗ₘ mu) ≫ mu)
    (unit_mul : (λ_ Z).inv ≫ (u ⊗ₘ e) ≫ mu = e) (mul_unit : (ρ_ Z).inv ≫ (e ⊗ₘ u) ≫ mu = e)
    (special : (AWY).adjoint mu ≫ mu = s • e)
    (frobenius : (e ⊗ₘ (AWY).adjoint mu) ≫ (α_ Z Z Z).inv ≫ (mu ⊗ₘ e) = mu ≫ (AWY).adjoint mu) :
    BundleCodeReads (S.outer.Tup (Fine.lastTwo Y.O.sort)) (Fine.wordTy (YB) ((CBaseY) Z)) :=
  cellBundleReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (X := (ExtCY).wordObj ((AlphY).rword Z)) (e := (AlphY).realize e.hom) (mu := (AlphY).rmul mu.hom)
    (u := (AlphY).runit u.hom) s
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) he)
    ((EActY).comp_mem ((ExtCY).appendIso_inv_actual _ _)
      (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hmu))
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hu)
    ((AlphY).rcode_idem (congrArg InducedCategory.Hom.hom e_idem :))
    ((AlphY).rcode_adj (congrArg InducedCategory.Hom.hom e_adj :))
    ((AlphY).rcode_mul_proj (congrArg InducedCategory.Hom.hom mul_proj :))
    ((AlphY).rcode_tensor_mul (congrArg InducedCategory.Hom.hom tensor_mul :))
    ((AlphY).rcode_unit_proj (congrArg InducedCategory.Hom.hom unit_proj :))
    ((AlphY).rcode_mul_assoc (congrArg InducedCategory.Hom.hom mul_assoc :))
    ((AlphY).rcode_unit_mul (congrArg InducedCategory.Hom.hom unit_mul :))
    ((AlphY).rcode_mul_unit (congrArg InducedCategory.Hom.hom mul_unit :))
    ((AlphY).rcode_special (congrArg InducedCategory.Hom.hom special :))
    ((AlphY).rcode_frobenius (congrArg InducedCategory.Hom.hom frobenius :))

/-- **The reads at every point pair of a range passage on a word over the alphabet of the cell**
(Lemma 15.17): the reads of its projection, its product and its unit before scaling (`cellBundleReadsOfMaps`). -/
noncomputable def cellBundleReads {Z : Detectors.Alpha.AWords (LObjY)} (B : RangePassage (AWY) Z)
    {mu : Z ⊗ Z ⟶ Z} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Z} {a b : ℂ} (hmul : B.mul = a • mu)
    (hunit : B.unit = b • u) (hab : a * b = 1) (he : B.e.hom ∈ (EActY).actual) (hmu : mu.hom ∈ (EActY).actual)
    (hu : u.hom ∈ (EActY).actual) :
    BundleCodeReads (S.outer.Tup (Fine.lastTwo Y.O.sort)) (Fine.wordTy (YB) ((CBaseY) Z)) :=
  cellBundleReadsOfMaps Y (((starRingEnd ℂ) a * a)⁻¹) he hmu hu B.e_idem B.e_adj (RangePassage.mul₀_proj hmul hab)
    (RangePassage.tensor_mul₀ hmul hab) (RangePassage.unit₀_proj hunit hab) (RangePassage.mul₀_assoc_cut hmul hab)
    (RangePassage.unit₀_mul_cut hmul hunit hab) (RangePassage.mul₀_unit_cut hmul hunit hab)
    (RangePassage.mul₀_special hmul hab) (RangePassage.mul₀_frobenius_cut hmul hab)


set_option maxHeartbeats 700000 in
/-- **The reads of the code of the centre of the cell at every point pair** (Lemma 15.17): the reads of
the centre projection, of the product and of the unit of the host before scaling. -/
noncomputable def zReads :
    BundleCodeReads (S.outer.Tup (Fine.lastTwo Y.O.sort)) (Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :=
  cellBundleReads Y (CentreY).toRangePassage
    (VacuumPassage.centreCode_mul_scaled (HostY) (CentresOneY).dB (CentresOneY).dB_pos
      (CentresOneY).centre_adjoint_one (CentresOneY).column_one
      (cellHost_mul_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm))
    (cellCentreLift_unit_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (cellCentreScale_ab Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (cellCentreLiftE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (cellCentreLiftMul₀_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (cellHostUnit₀_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)

/-- The scale `a = √d_B k_t k_f` of the product of the code of the centre of the cell. -/
abbrev za : ℂ :=
  cellCentreScaleA Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

/-- The scale `b = a⁻¹` of the unit of the code of the centre of the cell. -/
abbrev zb : ℂ :=
  cellCentreScaleB Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

/-- `za · zb = 1`. -/
theorem zab : za Y * zb Y = 1 :=
  cellCentreScale_ab Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

/-- The special constant of the reads is the inverse of `|za|²`. -/
theorem zReads_s : (zReads Y).s = ((starRingEnd ℂ) (za Y) * za Y)⁻¹ := rfl

/-- **The bundle of the code of the centre of the cell** (Lemma 15.17): on the pin tuples of the last two
slots with the coordinates of the base word of the host, the reads of the centre projection, of the product scaled by
`a` and of the unit scaled by `b`, a special dagger Frobenius code by flattening. -/
noncomputable def zBundle : Codes.FrobCode :=
  (zReads Y).code (zab Y) (by
    rw [zReads_s]
    exact inv_mul_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one (zab Y)))
      (left_ne_zero_of_mul_eq_one (zab Y))))

/-- The pin tuples of the last two slots of the cell. -/
abbrev zT : Type := S.outer.Tup (Fine.lastTwo Y.O.sort)

/-- The coordinates of the base word of the host of the cell. -/
abbrev zY : Type := Fine.wordTy (YB) ((CBaseY) (HostY).obj)

/-- The projection of the bundle. -/
abbrev zP : Matrix (zT Y × zY Y) (zT Y × zY Y) ℂ := (zBundle Y).P

/-- The product of the bundle. -/
abbrev zM : Matrix (zT Y × zY Y) ((zT Y × zY Y) × (zT Y × zY Y)) ℂ := (zBundle Y).m

end RNatCell

end SymPlGH.Evaluation.Odd.Record
