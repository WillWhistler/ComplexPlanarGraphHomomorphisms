module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobenius
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius

/-!
# The range of a closed projection on an isometry, and the closure from the rows (Lemma 15.16)

Lemma 15.16 (`D_0` and `A_0` are special dagger Frobenius subalgebras, with the products `s_R^(1/2) μ` and
`s_L^(1/2) μ` restricted; the twisted tensor product of two special algebras; `μ := s^(1/2) m_C`,
`ι := η_C / s^(1/2)`, and `C_0 = B` is special with the product `μ` and the unit `ι`).

Let `(A, m, η)` be a special dagger Frobenius algebra and `P` a self-adjoint idempotent of `A` fixing the unit.

* `RangeClosure.of_rows`: with the exposed row `m (P ⊗ 1) m^* = c` and the vacuum row `m (P ⊗ P) m^* = c P`, the
  range of `P` is closed under the product (`RangeClosure`), in a category where a map whose Gram vanishes is zero:
  the defect `(P ⊗ 1) m P - (P ⊗ P) m` has Gram `cP - cP - cP + cP = 0`.
* `RangeClosure.splitAlgebra`: for a closed `P` and an isometry `ι : X → A` onto its range (`ι^* ι = P`), the special
  dagger Frobenius algebra on `X` with the product `c^(-1/2) (ι ⊗ ι) m ι^*` and the unit `c^(1/2) η ι^*`; the laws are
  those of `A` and the laws of the range on the underlying maps (`RangeClosure.frobenius_under`), read through `ι`.
  The inclusion carries the product to the product of `A` scaled by `c^(-1/2)` (`splitAlgebra_mul_ι`) and the unit to
  the unit scaled by `c^(1/2)` (`splitAlgebra_unit_ι`).
* `Fine.twisted_unit_proj`, `Fine.twisted_exposed`, `Fine.twisted_vacuum`: for the twisted product of two special
  algebras through a crossing passing `P_L` on its passing strand and `P_R` on its passed strand, `P_R ⊗ P_L` fixes
  the unit and has the exposed and vacuum rows with the product of the scales.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

private theorem smul_tensorHom'' (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.tensorHom_def]

private theorem tensorHom_smul'' (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

namespace RangeClosure

variable {A : FrobeniusAlgebra d} {P : A.obj ⟶ A.obj} {c : ℝ}

/-! ### The closure from the two rows -/

/-- **A projection with the exposed and the vacuum rows is closed** (Lemma 15.16): the defect
`(P ⊗ 1) m P - (P ⊗ P) m` has Gram `cP - cP - cP + cP = 0`, so it vanishes when Grams detect zero. -/
theorem of_rows (idem : P ≫ P = P) (sa : d.adjoint P = P) (unit : A.unit ≫ P = A.unit)
    (exposed : d.adjoint A.mul ≫ (P ▷ A.obj) ≫ A.mul = (c : ℂ) • 𝟙 A.obj)
    (vac : d.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul = (c : ℂ) • P) (pos : 0 < c)
    (faithful : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 0 → f = 0) : RangeClosure A P c := by
  have e11 : (P ▷ A.obj) ≫ (P ▷ A.obj) = P ▷ A.obj := by rw [← comp_whiskerRight, idem]
  have e12 : (P ▷ A.obj) ≫ (P ⊗ₘ P) = P ⊗ₘ P := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, idem, Category.id_comp]
  have e21 : (P ⊗ₘ P) ≫ (P ▷ A.obj) = P ⊗ₘ P := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, idem, Category.comp_id]
  have e22 : (P ⊗ₘ P) ≫ (P ⊗ₘ P) = P ⊗ₘ P := by rw [tensorHom_comp_tensorHom, idem]
  have hadjT : d.adjoint (P ⊗ₘ P) = P ⊗ₘ P := by rw [Fine.adjoint_tensorHom', sa]
  set Y := (P ▷ A.obj) ≫ A.mul ≫ P - (P ⊗ₘ P) ≫ A.mul with hY
  have hadj : d.adjoint Y = P ≫ d.adjoint A.mul ≫ (P ▷ A.obj) - d.adjoint A.mul ≫ (P ⊗ₘ P) := by
    rw [hY, map_sub, d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, sa, d.adjoint_whiskerRight, sa, hadjT,
      Category.assoc]
  have key : d.adjoint Y ≫ Y = 0 := by
    rw [hadj, hY]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
    rw [reassoc_of% e11, reassoc_of% e12, reassoc_of% e21, reassoc_of% e22, reassoc_of% exposed, reassoc_of% vac,
      vac]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, idem, sub_self]
  have h0 : d.adjoint Y = 0 := faithful _ (by rw [d.adjoint_adjoint]; exact key)
  have hY0 : Y = 0 := by rw [← d.adjoint_adjoint Y, h0, map_zero]
  have closed : (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul := by
    rw [MonoidalCategory.tensorHom_id]
    exact sub_eq_zero.mp hY0
  exact ⟨idem, sa, closed, unit, vac, pos⟩

/-! ### The algebra on an isometry onto the range -/

variable (h : RangeClosure A P c) {X : C} (ι : X ⟶ A.obj) (iso : ι ≫ d.adjoint ι = 𝟙 X)
  (proj : d.adjoint ι ≫ ι = P)
include iso proj

/-- The projection fixes the isometry onto its range. -/
theorem split_ι_P : ι ≫ P = ι := by rw [← proj, ← Category.assoc, iso, Category.id_comp]

include h in
/-- The adjoint of the isometry `ι` absorbs the projection `P` onto its range. -/
theorem split_P_adj : P ≫ d.adjoint ι = d.adjoint ι := by
  have e := congrArg d.adjoint (split_ι_P ι iso proj)
  rwa [d.adjoint_comp, h.sa] at e

/-- The tensor square of `ι` lands in the tensor square of the range of `P`. -/
theorem split_ιι_P : (ι ⊗ₘ ι) ≫ (P ⊗ₘ P) = ι ⊗ₘ ι := by
  rw [tensorHom_comp_tensorHom, split_ι_P ι iso proj]

include h in
/-- The product of two elements of the range of `ι` lies in the range of `P`. -/
theorem split_ιι_mul_P : (ι ⊗ₘ ι) ≫ A.mul ≫ P = (ι ⊗ₘ ι) ≫ A.mul := by
  calc (ι ⊗ₘ ι) ≫ A.mul ≫ P = ((ι ⊗ₘ ι) ≫ (P ⊗ₘ P)) ≫ A.mul ≫ P := by rw [split_ιι_P ι iso proj]
    _ = (ι ⊗ₘ ι) ≫ ((P ⊗ₘ P) ≫ A.mul) := by rw [Category.assoc, h.rmul_eq]
    _ = (ι ⊗ₘ ι) ≫ A.mul := by rw [← Category.assoc, split_ιι_P ι iso proj]

omit proj in
/-- Maps into `X` are determined by their composites with the isometry `ι`. -/
theorem split_cancel {Y : C} {f g : Y ⟶ X} (e : f ≫ ι = g ≫ ι) : f = g := by
  calc f = f ≫ ι ≫ d.adjoint ι := by rw [iso, Category.comp_id]
    _ = (g ≫ ι) ≫ d.adjoint ι := by rw [← Category.assoc, e]
    _ = g := by rw [Category.assoc, iso, Category.comp_id]

omit proj in
/-- Maps into `X ⊗ X` are determined by their composites with `ι ⊗ ι`. -/
theorem split_cancel₂ {Y : C} {f g : Y ⟶ X ⊗ X} (e : f ≫ (ι ⊗ₘ ι) = g ≫ (ι ⊗ₘ ι)) : f = g := by
  have i2 : (ι ⊗ₘ ι) ≫ (d.adjoint ι ⊗ₘ d.adjoint ι) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, iso, MonoidalCategory.id_tensorHom_id]
  calc f = f ≫ (ι ⊗ₘ ι) ≫ (d.adjoint ι ⊗ₘ d.adjoint ι) := by rw [i2, Category.comp_id]
    _ = (g ≫ (ι ⊗ₘ ι)) ≫ (d.adjoint ι ⊗ₘ d.adjoint ι) := by rw [← Category.assoc, e]
    _ = g := by rw [Category.assoc, i2, Category.comp_id]

omit iso proj in
/-- The product of the range on the isometry: `c^(-1/2) (ι ⊗ ι) m ι^*`. -/
def splitMul : X ⊗ X ⟶ X := k c • ((ι ⊗ₘ ι) ≫ A.mul ≫ d.adjoint ι)

omit iso proj in
/-- The unit of the range on the isometry: `c^(1/2) η ι^*`. -/
def splitUnit : 𝟙_ C ⟶ X := k' c • (A.unit ≫ d.adjoint ι)

include h in
/-- **The inclusion carries the product of the range to the product of `A`**, scaled by `c^(-1/2)`. -/
theorem splitMul_ι : splitMul (A := A) (c := c) ι ≫ ι = k c • ((ι ⊗ₘ ι) ≫ A.mul) := by
  rw [splitMul, Linear.smul_comp, Category.assoc, Category.assoc, proj, split_ιι_mul_P h ι iso proj]

include h in
/-- **The inclusion carries the unit of the range to the unit of `A`**, scaled by `c^(1/2)`. -/
theorem splitUnit_ι : splitUnit (A := A) (c := c) ι ≫ ι = k' c • A.unit := by
  rw [splitUnit, Linear.smul_comp, Category.assoc, proj, h.unit]

include h in
/-- The product transported along the isometry `ι` is associative. -/
theorem split_assoc : (splitMul (A := A) (c := c) ι ▷ X) ≫ splitMul (A := A) (c := c) ι =
    (α_ X X X).hom ≫ (X ◁ splitMul (A := A) (c := c) ι) ≫ splitMul (A := A) (c := c) ι := by
  apply split_cancel ι iso
  have l : (splitMul (A := A) (c := c) ι ▷ X) ≫ (ι ⊗ₘ ι) = k c • (((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (A.mul ▷ A.obj)) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, splitMul_ι h ι iso proj,
      smul_tensorHom'', ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have r : (X ◁ splitMul (A := A) (c := c) ι) ≫ (ι ⊗ₘ ι) = k c • ((ι ⊗ₘ (ι ⊗ₘ ι)) ≫ (A.obj ◁ A.mul)) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, splitMul_ι h ι iso proj,
      tensorHom_smul'', ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc, splitMul_ι h ι iso proj, Linear.comp_smul]
  rw [← Category.assoc (splitMul ι ▷ X), l, ← Category.assoc (X ◁ splitMul ι), r]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [A.mul_assoc, ← Category.assoc (α_ X X X).hom, ← associator_naturality]
  simp only [Category.assoc]

include h in
/-- The transported unit is a left unit for the transported product. -/
theorem split_unit_mul : (λ_ X).inv ≫ (splitUnit (A := A) (c := c) ι ▷ X) ≫ splitMul (A := A) (c := c) ι = 𝟙 X := by
  apply split_cancel ι iso
  have u : (splitUnit (A := A) (c := c) ι ▷ X) ≫ (ι ⊗ₘ ι) = k' c • (A.unit ⊗ₘ ι) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, splitUnit_ι h ι iso proj,
      smul_tensorHom'']
  simp only [Category.assoc, splitMul_ι h ι iso proj, Linear.comp_smul]
  rw [← Category.assoc (splitUnit ι ▷ X), u, Linear.smul_comp, Linear.comp_smul, smul_smul, h.k_mul_k',
    one_smul, MonoidalCategory.tensorHom_def', Category.assoc, ← Category.assoc (λ_ X).inv,
    ← leftUnitor_inv_naturality, Category.assoc, A.unit_mul, Category.comp_id, Category.id_comp]

include h in
/-- The transported unit is a right unit for the transported product. -/
theorem split_mul_unit : (ρ_ X).inv ≫ (X ◁ splitUnit (A := A) (c := c) ι) ≫ splitMul (A := A) (c := c) ι = 𝟙 X := by
  apply split_cancel ι iso
  have u : (X ◁ splitUnit (A := A) (c := c) ι) ≫ (ι ⊗ₘ ι) = k' c • (ι ⊗ₘ A.unit) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, splitUnit_ι h ι iso proj,
      tensorHom_smul'']
  simp only [Category.assoc, splitMul_ι h ι iso proj, Linear.comp_smul]
  rw [← Category.assoc (X ◁ splitUnit ι), u, Linear.smul_comp, Linear.comp_smul, smul_smul, h.k_mul_k',
    one_smul, MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (ρ_ X).inv,
    ← rightUnitor_inv_naturality, Category.assoc, A.mul_unit, Category.comp_id, Category.id_comp]

include h in
/-- The transported Frobenius algebra is special. -/
theorem split_special : d.adjoint (splitMul (A := A) (c := c) ι) ≫ splitMul (A := A) (c := c) ι = 𝟙 X := by
  have mid : (d.adjoint ι ⊗ₘ d.adjoint ι) ≫ (ι ⊗ₘ ι) = P ⊗ₘ P := by rw [tensorHom_comp_tensorHom, proj]
  rw [splitMul, map_smulₛₗ, conj_k, Linear.smul_comp, Linear.comp_smul, smul_smul, d.adjoint_comp, d.adjoint_comp,
    d.adjoint_adjoint, Fine.adjoint_tensorHom']
  simp only [Category.assoc]
  rw [reassoc_of% mid, reassoc_of% h.special]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [split_P_adj h ι iso proj, iso, h.k_sq_mul_c, one_smul]

include h in
/-- On the image of `ι ⊗ ι`, the product followed by `ι*` equals the range product followed by
    `ι*`. -/
theorem split_mul_rm : (ι ⊗ₘ ι) ≫ A.mul ≫ d.adjoint ι = (ι ⊗ₘ ι) ≫ rangeMul A P ≫ d.adjoint ι := by
  rw [rangeMul]
  simp only [Category.assoc]
  rw [split_P_adj h ι iso proj, ← Category.assoc (ι ⊗ₘ ι) (P ⊗ₘ P), split_ιι_P ι iso proj]

include h in
/-- The adjoint of `ι ⊗ ι` is the tensor square of the adjoint of `ι`. -/
theorem split_adj_rm : d.adjoint (ι ⊗ₘ ι) = d.adjoint ι ⊗ₘ d.adjoint ι := Fine.adjoint_tensorHom' ι ι

include h in
/-- The transported product and coproduct satisfy the Frobenius law. -/
theorem split_frobenius :
    (X ◁ d.adjoint (splitMul (A := A) (c := c) ι)) ≫ (α_ X X X).inv ≫ (splitMul (A := A) (c := c) ι ▷ X) =
      splitMul (A := A) (c := c) ι ≫ d.adjoint (splitMul (A := A) (c := c) ι) := by
  obtain ⟨rm, hrm⟩ : ∃ rm, rm = rangeMul A P := ⟨_, rfl⟩
  have hfrob : (P ⊗ₘ d.adjoint rm) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫ (rm ⊗ₘ P) =
      rm ≫ d.adjoint rm := by rw [hrm]; exact h.frobenius_under
  have hrmP : rm ≫ P = rm := by rw [hrm]; exact h.rmul_P
  have hadj : d.adjoint rm = P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [hrm]; exact h.adjoint_rmul
  have pR : d.adjoint rm ≫ (P ⊗ₘ P) = d.adjoint rm := by
    rw [hadj, Category.assoc, Category.assoc, h.pp_idem]
  have pL : P ≫ d.adjoint rm = d.adjoint rm := by rw [hadj, ← Category.assoc, h.idem]
  have eM : splitMul (A := A) (c := c) ι = k c • ((ι ⊗ₘ ι) ≫ rm ≫ d.adjoint ι) := by
    rw [splitMul, split_mul_rm h ι iso proj, hrm]
  have eA : d.adjoint (splitMul (A := A) (c := c) ι) =
      k c • (ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι)) := by
    rw [eM, map_smulₛₗ, conj_k, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, split_adj_rm h ι iso proj,
      Category.assoc]
  apply split_cancel₂ ι iso
  rw [eA, eM]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have r1 : (((ι ⊗ₘ ι) ≫ rm ≫ d.adjoint ι) ▷ X) ≫ (ι ⊗ₘ ι) = ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (rm ⊗ₘ P) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
      Category.assoc, proj, hrmP, tensorHom_comp_tensorHom, split_ι_P ι iso proj]
  have r2 : (X ◁ (ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι))) ≫ (α_ X X X).inv ≫ ((ι ⊗ₘ ι) ⊗ₘ ι) =
      (ι ⊗ₘ (ι ≫ d.adjoint rm)) ≫ (α_ A.obj A.obj A.obj).inv := by
    rw [← associator_inv_naturality, ← Category.assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, proj, pR]
  have r3 : (ι ⊗ₘ ι) ≫ (P ⊗ₘ d.adjoint rm) ≫ (P ⊗ₘ (P ⊗ₘ P)) = ι ⊗ₘ (ι ≫ d.adjoint rm) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.idem, split_ι_P ι iso proj, pR]
  have lhs : (X ◁ (ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι)) ≫ (α_ X X X).inv ≫
      (((ι ⊗ₘ ι) ≫ rm ≫ d.adjoint ι) ▷ X)) ≫ (ι ⊗ₘ ι) =
      (ι ⊗ₘ ι) ≫ (P ⊗ₘ d.adjoint rm) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫ (rm ⊗ₘ P) := by
    calc (X ◁ (ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι)) ≫ (α_ X X X).inv ≫
          (((ι ⊗ₘ ι) ≫ rm ≫ d.adjoint ι) ▷ X)) ≫ (ι ⊗ₘ ι)
        = (X ◁ (ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι))) ≫ (α_ X X X).inv ≫
            ((((ι ⊗ₘ ι) ≫ rm ≫ d.adjoint ι) ▷ X) ≫ (ι ⊗ₘ ι)) := by simp only [Category.assoc]
      _ = ((X ◁ (ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι))) ≫ (α_ X X X).inv ≫ ((ι ⊗ₘ ι) ⊗ₘ ι)) ≫
            (rm ⊗ₘ P) := by rw [r1]; simp only [Category.assoc]
      _ = ((ι ⊗ₘ (ι ≫ d.adjoint rm)) ≫ (α_ A.obj A.obj A.obj).inv) ≫ (rm ⊗ₘ P) := by rw [r2]
      _ = ((ι ⊗ₘ ι) ≫ (P ⊗ₘ d.adjoint rm) ≫ (P ⊗ₘ (P ⊗ₘ P))) ≫ (α_ A.obj A.obj A.obj).inv ≫ (rm ⊗ₘ P) := by
          rw [r3, Category.assoc]
      _ = _ := by simp only [Category.assoc]
  have rhs : (((ι ⊗ₘ ι) ≫ rm ≫ d.adjoint ι) ≫ ι ≫ d.adjoint rm ≫ (d.adjoint ι ⊗ₘ d.adjoint ι)) ≫ (ι ⊗ₘ ι) =
      (ι ⊗ₘ ι) ≫ rm ≫ d.adjoint rm := by
    have mid : (d.adjoint ι ⊗ₘ d.adjoint ι) ≫ (ι ⊗ₘ ι) = P ⊗ₘ P := by rw [tensorHom_comp_tensorHom, proj]
    simp only [Category.assoc]
    rw [mid, pR, reassoc_of% proj, pL]
  rw [lhs, rhs, hfrob]

/-- **The range of a closed projection on an isometry onto it is a special dagger Frobenius algebra** (Lemma 15.16):
the product `c^(-1/2) (ι ⊗ ι) m ι^*` and the unit `c^(1/2) η ι^*`. -/
def splitAlgebra : FrobeniusAlgebra d where
  obj := X
  mul := splitMul (A := A) (c := c) ι
  unit := splitUnit (A := A) (c := c) ι
  mul_assoc := split_assoc h ι iso proj
  unit_mul := split_unit_mul h ι iso proj
  mul_unit := split_mul_unit h ι iso proj
  special := split_special h ι iso proj
  frobenius := split_frobenius h ι iso proj

/-- The multiplication of the split range algebra is the scaled compressed multiplication. -/
theorem splitAlgebra_mul : (h.splitAlgebra ι iso proj).mul = k c • ((ι ⊗ₘ ι) ≫ A.mul ≫ d.adjoint ι) := rfl

/-- The unit of the split range algebra is the scaled compressed unit. -/
theorem splitAlgebra_unit : (h.splitAlgebra ι iso proj).unit = k' c • (A.unit ≫ d.adjoint ι) := rfl

end RangeClosure

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj} {PR : AR.obj ⟶ AR.obj}
  {PL : AL.obj ⟶ AL.obj}

end SymPlGH.Evaluation.Odd.Fine
