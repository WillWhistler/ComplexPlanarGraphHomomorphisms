module

public import SymPlGH.Evaluation.Odd.Codes.CutLift
public import SymPlGH.Evaluation.Odd.Codes.LiftedCodeAssembly

/-!
# The laws at the cut from the matrices read at the cut (Section 27)

See Section 27.

A product `m` and a unit `e` on a neutral object, read at a point through the comparisons of the
block reading (`readMulA`-style: `M = read m · cmpL`, `η = read e · 1`), satisfy the laws of a code
at that point as block equalities as soon as the matrices `M`, `η` satisfy the special dagger
Frobenius equations; and likewise for the crossings, read as `R = cmpLᴴ · read c · cmpL`. These
are the converse directions of `BlockReading.frobenius_matrix` and of `LiftedCodeFamily.readCross_*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure
  SymPlGH.CopyPartition
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

namespace BlockReading

variable (B : BlockReading d)

/-- The product read at a point. -/
def mulAt {X : C} (m : X ⊗ X ⟶ X) (α : B.Pt) : Matrix (B.idx X α α) (B.idx X α α × B.idx X α α) ℂ :=
  B.read m α α * B.cmpL X X α α

/-- The unit read at a point. -/
def unitAt {X : C} (e : 𝟙_ C ⟶ X) (α : B.Pt) : Matrix (B.idx X α α) Unit ℂ :=
  B.read e α α * Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ))

variable {B}

/-- The block reading of a multiplication on a neutral object is its cut matrix times the adjoint
    left comparison. -/
theorem read_mul_eq {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (α : B.Pt) :
    B.read m α α = B.mulAt m α * (B.cmpL X X α α)ᴴ := by
  rw [mulAt, Matrix.mul_assoc, B.cmpL_coiso hX _ α α, Matrix.mul_one]

/-- The unit column of the unit object. -/
theorem unitCol_eq (α : B.Pt) :
    (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ))) *
      (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ)))ᴴ = 1 := by
  have e := B.unitIdx α
  ext i j
  have hij : i = j := e.injective (Subsingleton.elim _ _)
  subst hij
  simp [Matrix.mul_apply]

/-- The block reading of a unit is its cut matrix times the adjoint unit column. -/
theorem read_unit_eq {X : C} (e : 𝟙_ C ⟶ X) (α : B.Pt) :
    B.read e α α = B.unitAt e α *
      (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ)))ᴴ := by
  rw [unitAt, Matrix.mul_assoc, unitCol_eq, Matrix.mul_one]

/-- **Associativity at a point.** -/
theorem cut_assoc {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (α : B.Pt)
    (h : B.mulAt m α * multiplyFirstPair (B.mulAt m α) =
      B.mulAt m α * ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ B.mulAt m α)) :
    B.read ((m ▷ X) ≫ m) α α = B.read ((α_ X X X).hom ≫ (X ◁ m) ≫ m) α α := by
  have hXX := B.neutral_tensor hX hX
  have c1 := B.cmpL_iso hX X α α
  have am := assocMat_adjoint_mul (A := B.idx X α α) (E := B.idx X α α) (F := B.idx X α α)
  simp only [B.read_comp]
  rw [B.read_whiskerRight _ _ hXX hX, B.read_whiskerLeft _ _ hX, B.read_assocL _ hX hX,
    read_mul_eq hX m α]
  rw [multiplyFirstPair_eq] at h
  have h' : B.mulAt m α * (B.mulAt m α ⊗ₖ (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ)) =
      B.mulAt m α * ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ B.mulAt m α) *
        assocMat (B.idx X α α) (B.idx X α α) (B.idx X α α) := by
    rw [← h]; simp only [Matrix.mul_assoc, am, Matrix.mul_one]
  simp only [Matrix.mul_assoc, BlockReading.iso_cancel (B.cmpL_iso hX _ α α)]
  rw [show (B.mulAt m α * (B.cmpL X X α α)ᴴ) ⊗ₖ (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) =
      (B.mulAt m α ⊗ₖ (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ)) *
        ((B.cmpL X X α α)ᴴ ⊗ₖ (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  rw [show (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ (B.mulAt m α * (B.cmpL X X α α)ᴴ) =
      ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ B.mulAt m α) *
        ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ (B.cmpL X X α α)ᴴ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.mulAt m α), h']
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ (B.cmpL X X α α)ᴴ),
    ← Matrix.mul_kronecker_mul, c1, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul]

/-- Conjugation by a coisometry is injective. -/
theorem conj_inj {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {c : Matrix P Q ℂ} (coiso : c * cᴴ = 1) {M N : Matrix P P ℂ}
    (h : cᴴ * M * c = cᴴ * N * c) : M = N := by
  calc M = (c * cᴴ) * M * (c * cᴴ) := by rw [coiso, Matrix.one_mul, Matrix.mul_one]
    _ = c * (cᴴ * M * c) * cᴴ := by simp only [Matrix.mul_assoc]
    _ = c * (cᴴ * N * c) * cᴴ := by rw [h]
    _ = N := by
      simp only [Matrix.mul_assoc]
      rw [coiso, Matrix.mul_one, ← Matrix.mul_assoc, coiso, Matrix.one_mul]

/-- **Left unit at a point.** -/
theorem cut_unit_mul {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (e : 𝟙_ C ⟶ X) (α : B.Pt)
    (h : B.mulAt m α * insertLeftUnit (B.unitAt e α) = 1) :
    B.read ((λ_ X).inv ≫ (e ▷ X) ≫ m) α α = B.read (𝟙 X) α α := by
  simp only [B.read_comp, B.read_id]
  rw [B.read_whiskerRight _ _ B.neutral_unit hX, ← d.adjoint_leftUnitor, B.read_adjoint,
    B.read_leftUnitor, conjTranspose_mul, conjTranspose_conjTranspose]
  refine (?_ : _ = B.mulAt m α * insertLeftUnit (B.unitAt e α)).trans h
  rw [unitAt, ← kron_mul_unitCol _ _ rfl, mulAt]
  simp only [Matrix.mul_assoc, BlockReading.iso_cancel (B.cmpL_iso B.neutral_unit X α α)]

/-- **Right unit at a point.** -/
theorem cut_mul_unit {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (e : 𝟙_ C ⟶ X) (α : B.Pt)
    (h : B.mulAt m α * insertRightUnit (B.unitAt e α) = 1) :
    B.read ((ρ_ X).inv ≫ (X ◁ e) ≫ m) α α = B.read (𝟙 X) α α := by
  simp only [B.read_comp, B.read_id]
  rw [B.read_whiskerLeft _ _ hX, ← d.adjoint_rightUnitor, B.read_adjoint,
    B.read_rightUnitor, conjTranspose_mul, conjTranspose_conjTranspose,
    ← B.cmp_agree hX B.neutral_unit]
  refine (?_ : _ = B.mulAt m α * insertRightUnit (B.unitAt e α)).trans h
  rw [unitAt, ← unitCol_kron_mul _ _ rfl, mulAt]
  simp only [Matrix.mul_assoc, BlockReading.iso_cancel (B.cmpL_iso hX (𝟙_ C) α α)]

/-- **Specialness at a point.** -/
theorem cut_special {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (α : B.Pt)
    (h : B.mulAt m α * (B.mulAt m α)ᴴ = 1) :
    B.read (d.adjoint m ≫ m) α α = B.read (𝟙 X) α α := by
  simp only [B.read_comp, B.read_id, B.read_adjoint]
  rw [read_mul_eq hX, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (B.cmpL X X α α)ᴴ, B.cmpL_iso hX X α α, Matrix.one_mul, h]

/-- **The Frobenius law at a point.** -/
theorem cut_frobenius {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (α : B.Pt)
    (h : (B.mulAt m α)ᴴ * B.mulAt m α = multiplyFirstPair (B.mulAt m α) *
      ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ B.mulAt m α)ᴴ) :
    B.read ((X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X)) α α =
      B.read (m ≫ d.adjoint m) α α := by
  have hXX := B.neutral_tensor hX hX
  have c1 := B.cmpL_iso hX X α α
  have c2 := B.cmpL_coiso hX X α α
  have d1 := B.cmpL_iso hXX X α α
  have e1 := B.cmpL_iso hX (X ⊗ X) α α
  apply conj_inj c2
  simp only [B.read_comp]
  rw [B.read_whiskerRight _ _ hXX hX, B.read_whiskerLeft _ _ hX, ← d.adjoint_associator,
    B.read_adjoint, B.read_assocL _ hX hX, B.read_adjoint]
  rw [multiplyFirstPair_eq, conjTranspose_kronecker, conjTranspose_one] at h
  simp only [read_mul_eq hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc,
    BlockReading.iso_cancel c1, BlockReading.iso_cancel d1, BlockReading.iso_cancel e1,
    BlockReading.kron_mul_kron_assoc, Matrix.mul_one, c1]
  simpa only [Matrix.mul_assoc, Matrix.conjTranspose_mul] using h.symm

/-- Two-sided multiplication by an isometry and a coisometry is injective. -/
theorem conj_inj2 {P Q P' Q' : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype P'] [DecidableEq P'] [Fintype Q'] [DecidableEq Q']
    {U : Matrix P' P ℂ} {V : Matrix Q Q' ℂ} (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1)
    {M N : Matrix P Q ℂ} (h : U * M * V = U * N * V) : M = N := by
  calc M = (Uᴴ * U) * M * (V * Vᴴ) := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * M * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * N * V) * Vᴴ := by rw [h]
    _ = N := by
      simp only [Matrix.mul_assoc]
      rw [hV, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]

variable (B) in
/-- A crossing read at a point. -/
def crossAt {X Y : C} (c : X ⊗ Y ⟶ Y ⊗ X) (α : B.Pt) :
    Matrix (B.idx Y α α × B.idx X α α) (B.idx X α α × B.idx Y α α) ℂ :=
  (B.cmpL Y X α α)ᴴ * B.read c α α * B.cmpL X Y α α

/-- The block reading of a crossing of neutral objects is its cut matrix conjugated by the left
    comparisons. -/
theorem read_cross_eq {X Y : C} (hX : B.neutral X) (hY : B.neutral Y) (c : X ⊗ Y ⟶ Y ⊗ X)
    (α : B.Pt) : B.read c α α = B.cmpL Y X α α * B.crossAt c α * (B.cmpL X Y α α)ᴴ := by
  rw [crossAt]
  simp only [Matrix.mul_assoc]
  rw [LiftedCodeFamily.coiso_cancel (B.cmpL_coiso hY _ α α), B.cmpL_coiso hX _ α α,
    Matrix.mul_one]

/-- **Braided commutativity at a point.** -/
theorem cut_comm {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) (α : B.Pt)
    (h : B.mulAt m α * B.crossAt c α = B.mulAt m α) :
    B.read (c ≫ m) α α = B.read m α α := by
  rw [B.read_comp, read_cross_eq hX hX, read_mul_eq hX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.cmpL X X α α)ᴴ, B.cmpL_iso hX X α α, Matrix.one_mul,
    ← Matrix.mul_assoc, h]

/-- **The self-crossing fixes the coproduct at a point.** -/
theorem cut_fixesCopy {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (c : X ⊗ X ⟶ X ⊗ X)
    (α : B.Pt) (h : B.crossAt c α * (B.mulAt m α)ᴴ = (B.mulAt m α)ᴴ) :
    B.read (d.adjoint m ≫ c) α α = B.read (d.adjoint m) α α := by
  rw [B.read_comp, B.read_adjoint, read_cross_eq hX hX, read_mul_eq hX]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.cmpL X X α α)ᴴ, B.cmpL_iso hX X α α, Matrix.one_mul,
    h]

/-- **The norm of the unit at a point.** -/
theorem cut_unit_norm {X : C} (e : 𝟙_ C ⟶ X) (α : B.Pt) (s : ℂ)
    (h : (B.unitAt e α)ᴴ * B.unitAt e α = s • 1) :
    B.read (e ≫ d.adjoint e) α α = B.read (s • 𝟙 (𝟙_ C)) α α := by
  rw [B.read_comp, B.read_adjoint, B.read_smul, B.read_id, read_unit_eq e]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (B.unitAt e α)ᴴ, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    unitCol_eq]

/-- **The crossing is natural for the product at a point.** -/
theorem cut_cross_mul {X Y : C} (hX : B.neutral X) (hY : B.neutral Y) (m : X ⊗ X ⟶ X)
    (c : X ⊗ Y ⟶ Y ⊗ X) (α : B.Pt)
    (h : MatrixPassNatural (successiveCablePassage (B.crossAt c α) (B.crossAt c α))
      (B.crossAt c α) (B.mulAt m α)) :
    B.read ((m ▷ Y) ≫ c) α α = B.read ((α_ X X Y).hom ≫ (X ◁ c) ≫ (α_ X Y X).inv ≫
      (c ▷ X) ≫ (α_ Y X X).hom ≫ (Y ◁ m)) α α := by
  have hXX := B.neutral_tensor hX hX
  have hXY := B.neutral_tensor hX hY
  have hYX := B.neutral_tensor hY hX
  have hU : ((B.cmpL Y X α α)ᴴ)ᴴ * (B.cmpL Y X α α)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, B.cmpL_coiso hY X α α]
  have hV : (B.cmpL (X ⊗ X) Y α α * (B.cmpL X X α α ⊗ₖ (1 : Matrix (B.idx Y α α) (B.idx Y α α) ℂ))) *
      (B.cmpL (X ⊗ X) Y α α * (B.cmpL X X α α ⊗ₖ (1 : Matrix (B.idx Y α α) (B.idx Y α α) ℂ)))ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      B.cmpL_coiso hX X α α, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul,
      B.cmpL_coiso hXX Y α α]
  apply conj_inj2 hU hV
  simp only [B.read_comp]
  rw [B.read_whiskerRight _ _ hXX hX, B.read_whiskerLeft _ _ hX, B.read_whiskerRight _ _ hXY hYX,
    B.read_whiskerLeft _ _ hY, B.read_assocL _ hX hX, B.read_assocL _ hY hX,
    ← d.adjoint_associator, B.read_adjoint, B.read_assocL _ hX hY]
  simp only [read_mul_eq hX, read_cross_eq hX hY, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    Matrix.mul_assoc, BlockReading.kron_mul_kron_assoc, Matrix.mul_one,
    BlockReading.iso_cancel (B.cmpL_iso hX _ α α), BlockReading.iso_cancel (B.cmpL_iso hY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hXX _ α α), BlockReading.iso_cancel (B.cmpL_iso hXY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hYX _ α α), B.cmpL_iso hX _ α α,
    Matrix.one_kronecker_one, ← Matrix.mul_kronecker_mul]
  unfold MatrixPassNatural at h
  rw [successive_eq_assocMat] at h
  simpa only [Matrix.mul_assoc] using h

/-- The unit inclusion is a coisometry. -/
theorem unitIn_mul_adjoint (Yi : Type) [Fintype Yi] [DecidableEq Yi] :
    unitIn Yi * (unitIn Yi)ᴴ = 1 := by
  ext y y'
  simp only [unitIn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero,
    mul_ite, mul_one, mul_zero]
  by_cases h : y = y' <;> simp [h, eq_comm]

/-- **The crossing is natural for the unit at a point.** -/
theorem cut_cross_unit {X Y : C} (hX : B.neutral X) (hY : B.neutral Y) (e : 𝟙_ C ⟶ X)
    (c : X ⊗ Y ⟶ Y ⊗ X) (α : B.Pt)
    (h : MatrixPassNatural (unitCarrierPassage (H := B.idx Y α α)) (B.crossAt c α)
      (B.unitAt e α)) :
    B.read ((λ_ Y).inv ≫ (e ▷ Y) ≫ c) α α = B.read ((ρ_ Y).inv ≫ (Y ◁ e)) α α := by
  have hU : ((B.cmpL Y X α α)ᴴ)ᴴ * (B.cmpL Y X α α)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, B.cmpL_coiso hY X α α]
  apply conj_inj2 hU (unitIn_mul_adjoint (B.idx Y α α))
  simp only [B.read_comp]
  rw [B.read_whiskerRight _ _ B.neutral_unit hX, ← d.adjoint_leftUnitor, B.read_adjoint,
    B.read_leftUnitor, B.read_whiskerLeft _ _ hY, ← d.adjoint_rightUnitor, B.read_adjoint,
    B.read_rightUnitor, ← B.cmp_agree hY B.neutral_unit]
  simp only [read_cross_eq hX hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, BlockReading.iso_cancel (B.cmpL_iso hX _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso B.neutral_unit _ α α)]
  unfold MatrixPassNatural at h
  rw [unitAt, ← unitLeft_placement, ← unitRight_placement] at h
  simpa only [Matrix.mul_assoc] using h

/-- **The braid relation at a point.** -/
theorem cut_braid {X Y Z : C} (hX : B.neutral X) (hY : B.neutral Y) (hZ : B.neutral Z)
    (cXY : X ⊗ Y ⟶ Y ⊗ X) (cXZ : X ⊗ Z ⟶ Z ⊗ X) (cYZ : Y ⊗ Z ⟶ Z ⊗ Y) (α : B.Pt)
    (h : ProbeHalfBraid (B.crossAt cXY α) (B.crossAt cXZ α) (B.crossAt cYZ α)) :
    B.read ((cXY ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ cXZ) ≫ (α_ Y Z X).inv ≫ (cYZ ▷ X) ≫
      (α_ Z Y X).hom) α α =
    B.read ((α_ X Y Z).hom ≫ (X ◁ cYZ) ≫ (α_ X Z Y).inv ≫ (cXZ ▷ Y) ≫ (α_ Z X Y).hom ≫
      (Z ◁ cXY)) α α := by
  have hXY := B.neutral_tensor hX hY
  have hYX := B.neutral_tensor hY hX
  have hXZ := B.neutral_tensor hX hZ
  have hZX := B.neutral_tensor hZ hX
  have hYZ := B.neutral_tensor hY hZ
  have hZY := B.neutral_tensor hZ hY
  have hU : (((1 : Matrix (B.idx Z α α) (B.idx Z α α) ℂ) ⊗ₖ B.cmpL Y X α α)ᴴ *
      (B.cmpL Z (Y ⊗ X) α α)ᴴ)ᴴ * (((1 : Matrix (B.idx Z α α) (B.idx Z α α) ℂ) ⊗ₖ
        B.cmpL Y X α α)ᴴ * (B.cmpL Z (Y ⊗ X) α α)ᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      B.cmpL_coiso hY X α α, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul,
      B.cmpL_coiso hZ (Y ⊗ X) α α]
  have hV : (B.cmpL (X ⊗ Y) Z α α * (B.cmpL X Y α α ⊗ₖ (1 : Matrix (B.idx Z α α) (B.idx Z α α) ℂ)) *
      (assocMat (B.idx X α α) (B.idx Y α α) (B.idx Z α α))ᴴ) *
      (B.cmpL (X ⊗ Y) Z α α * (B.cmpL X Y α α ⊗ₖ (1 : Matrix (B.idx Z α α) (B.idx Z α α) ℂ)) *
      (assocMat (B.idx X α α) (B.idx Y α α) (B.idx Z α α))ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (assocMat _ _ _)ᴴ, assocMat_adjoint_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, B.cmpL_coiso hX Y α α,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, B.cmpL_coiso hXY Z α α]
  apply conj_inj2 hU hV
  simp only [B.read_comp, ← d.adjoint_associator, B.read_adjoint]
  rw [B.read_whiskerRight _ _ hXY hYX, B.read_whiskerRight _ _ hYZ hZY,
    B.read_whiskerRight _ _ hXZ hZX, B.read_whiskerLeft _ _ hX, B.read_whiskerLeft _ _ hY,
    B.read_whiskerLeft _ _ hZ, B.read_assocL _ hY hX, B.read_assocL _ hY hZ, B.read_assocL _ hZ hY,
    B.read_assocL _ hX hY, B.read_assocL _ hX hZ, B.read_assocL _ hZ hX]
  simp only [read_cross_eq hX hY, read_cross_eq hX hZ, read_cross_eq hY hZ,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc,
    BlockReading.kron_mul_kron_assoc, Matrix.mul_one, Matrix.one_mul,
    BlockReading.iso_cancel (B.cmpL_iso hX _ α α), BlockReading.iso_cancel (B.cmpL_iso hY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hZ _ α α), BlockReading.iso_cancel (B.cmpL_iso hXY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hYX _ α α), BlockReading.iso_cancel (B.cmpL_iso hXZ _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hZX _ α α), BlockReading.iso_cancel (B.cmpL_iso hYZ _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hZY _ α α), B.cmpL_iso hX _ α α, B.cmpL_iso hY _ α α,
    Matrix.one_kronecker_one, BlockReading.assocMat_mul_adjoint]
  rw [probeHalfBraid_iff_matrices] at h
  simp only [firstTwoProbeMatrix, submatrix_assoc_symm, Matrix.mul_assoc] at h
  exact h.symm

end BlockReading

end SymPlGH.Evaluation.Odd.Codes
