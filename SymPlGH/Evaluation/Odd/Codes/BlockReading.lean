module

public import SymPlGH.Evaluation.Odd.Structure.Opened
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# The reading of the opened category by blocks over the points of the reference

Lemma 13.19: the merges on the two words identify the opening
of any such map with a matrix of endomorphisms of the regular bimodule. These entries are in the
finite-dimensional commutative C*-algebra `Z(K)`. Applying a single character to every entry, the
tensor product is the ordinary Kronecker product; Section 15 (the old slot
maps into the bundle by the relative unit, in coordinate copies with `s` points over each old
point).

An object `X` of the opened category over `K` is read, at a pair of points `α, β` of `K` (characters
of its centre), as the multiplicity space `idx X α β` of its `(α, β)` block, and a map as the matrix
of its `(α, β)` block (`BlockReading`). The neutral objects (those commuting with the positions) are
diagonal. A tensor product with a neutral factor is read as the Kronecker product of the blocks
through unitary comparisons (`cmpL` for a neutral left factor, `cmpR` for a neutral right factor),
with the associator and the unitors read as the reassociation and the unit. For arbitrary factors the
`(α, β)` block of `X ⊗ Y` is the orthogonal sum over the middle points `γ` of `idx X α γ × idx Y γ β`
(`cmp`, `cmp_iso`, `cmp_complete`, `read_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open scoped Kronecker

universe u v

/-- The reassociation of a triple product of index sets, as a matrix. -/
def assocMat (A B E : Type) [DecidableEq A] [DecidableEq B] [DecidableEq E] :
    Matrix (A × (B × E)) ((A × B) × E) ℂ :=
  Matrix.of fun p q => if q = (Equiv.prodAssoc A B E).symm p then 1 else 0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The reading by blocks over the points of the reference.** -/
structure BlockReading (d : MonoidalDagger C) where
  /-- The points of the reference. -/
  Pt : Type
  [ptFin : Fintype Pt]
  [ptDec : DecidableEq Pt]
  /-- The multiplicity space of the `(α, β)` block of an object. -/
  idx : C → Pt → Pt → Type
  [fin : ∀ X α β, Fintype (idx X α β)]
  [dec : ∀ X α β, DecidableEq (idx X α β)]
  read : ∀ {X Y : C}, (X ⟶ Y) → ∀ α β, Matrix (idx Y α β) (idx X α β) ℂ
  read_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) α β, read (f ≫ g) α β = read g α β * read f α β
  read_id : ∀ (X : C) α β, read (𝟙 X) α β = 1
  read_add : ∀ {X Y : C} (f g : X ⟶ Y) α β, read (f + g) α β = read f α β + read g α β
  read_smul : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y) α β, read (c • f) α β = c • read f α β
  read_adjoint : ∀ {X Y : C} (f : X ⟶ Y) α β, read (d.adjoint f) α β = (read f α β)ᴴ
  /-- The blocks determine the map. -/
  faithful : ∀ {X Y : C} (f g : X ⟶ Y), (∀ α β, read f α β = read g α β) → f = g
  /-- The neutral objects: diagonal, closed under tensor products, containing the unit. -/
  neutral : C → Prop
  neutral_diag : ∀ {X : C}, neutral X → ∀ α β, α ≠ β → IsEmpty (idx X α β)
  neutral_tensor : ∀ {X Y : C}, neutral X → neutral Y → neutral (X ⊗ Y)
  neutral_unit : neutral (𝟙_ C)
  /-- The unit is read as `ℂ` at every point. -/
  unitIdx : ∀ α, idx (𝟙_ C) α α ≃ Unit
  /-- The comparisons of a tensor product with a neutral left or right factor. -/
  cmpL : ∀ (X Y : C) α β, Matrix (idx (X ⊗ Y) α β) (idx X α α × idx Y α β) ℂ
  cmpR : ∀ (X Y : C) α β, Matrix (idx (X ⊗ Y) α β) (idx X α β × idx Y β β) ℂ
  cmpL_iso : ∀ {X : C}, neutral X → ∀ Y α β, (cmpL X Y α β)ᴴ * cmpL X Y α β = 1
  cmpL_coiso : ∀ {X : C}, neutral X → ∀ Y α β, cmpL X Y α β * (cmpL X Y α β)ᴴ = 1
  cmpR_iso : ∀ {Y : C}, neutral Y → ∀ X α β, (cmpR X Y α β)ᴴ * cmpR X Y α β = 1
  cmpR_coiso : ∀ {Y : C}, neutral Y → ∀ X α β, cmpR X Y α β * (cmpR X Y α β)ᴴ = 1
  cmp_agree : ∀ {X Y : C}, neutral X → neutral Y → ∀ α, cmpL X Y α α = cmpR X Y α α
  read_tensorL : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'), neutral X → neutral Y → ∀ α β,
    read (f ⊗ₘ g) α β = cmpL Y Y' α β * (read f α α ⊗ₖ read g α β) * (cmpL X X' α β)ᴴ
  read_tensorR : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'), neutral X' → neutral Y' → ∀ α β,
    read (f ⊗ₘ g) α β = cmpR Y Y' α β * (read f α β ⊗ₖ read g β β) * (cmpR X X' α β)ᴴ
  /-- The associator with the non-neutral factor last, in the middle, or first. -/
  read_assocL : ∀ {X Y : C} (Z : C), neutral X → neutral Y → ∀ α β, read (α_ X Y Z).hom α β =
    cmpL X (Y ⊗ Z) α β * ((1 : Matrix (idx X α α) (idx X α α) ℂ) ⊗ₖ cmpL Y Z α β) *
      assocMat (idx X α α) (idx Y α α) (idx Z α β) *
      ((cmpL X Y α α)ᴴ ⊗ₖ (1 : Matrix (idx Z α β) (idx Z α β) ℂ)) * (cmpL (X ⊗ Y) Z α β)ᴴ
  read_assocM : ∀ {X Z : C} (Y : C), neutral X → neutral Z → ∀ α β, read (α_ X Y Z).hom α β =
    cmpL X (Y ⊗ Z) α β * ((1 : Matrix (idx X α α) (idx X α α) ℂ) ⊗ₖ cmpR Y Z α β) *
      assocMat (idx X α α) (idx Y α β) (idx Z β β) *
      ((cmpL X Y α β)ᴴ ⊗ₖ (1 : Matrix (idx Z β β) (idx Z β β) ℂ)) * (cmpR (X ⊗ Y) Z α β)ᴴ
  read_assocR : ∀ {Y Z : C} (X : C), neutral Y → neutral Z → ∀ α β, read (α_ X Y Z).hom α β =
    cmpR X (Y ⊗ Z) α β * ((1 : Matrix (idx X α β) (idx X α β) ℂ) ⊗ₖ cmpR Y Z β β) *
      assocMat (idx X α β) (idx Y β β) (idx Z β β) *
      ((cmpR X Y α β)ᴴ ⊗ₖ (1 : Matrix (idx Z β β) (idx Z β β) ℂ)) * (cmpR (X ⊗ Y) Z α β)ᴴ
  /-- The unitors read as the unit `ℂ`. -/
  read_leftUnitor : ∀ (X : C) α β, read (λ_ X).hom α β =
    Matrix.of (fun (x : idx X α β) (p : idx (𝟙_ C) α α × idx X α β) => if p.2 = x then (1 : ℂ) else 0) *
      (cmpL (𝟙_ C) X α β)ᴴ
  read_rightUnitor : ∀ (X : C) α β, read (ρ_ X).hom α β =
    Matrix.of (fun (x : idx X α β) (p : idx X α β × idx (𝟙_ C) β β) => if p.1 = x then (1 : ℂ) else 0) *
      (cmpR X (𝟙_ C) α β)ᴴ
  /-- The comparison of a tensor product at a middle point `γ`, for arbitrary factors: the
  `(α, β)` block of `X ⊗ Y` receives `idx X α γ × idx Y γ β` isometrically. -/
  cmp : ∀ (X Y : C) α γ β, Matrix (idx (X ⊗ Y) α β) (idx X α γ × idx Y γ β) ℂ
  cmp_iso : ∀ (X Y : C) α γ β, (cmp X Y α γ β)ᴴ * cmp X Y α γ β = 1
  /-- The middle points resolve the block of a tensor product. -/
  cmp_complete : ∀ (X Y : C) α β, ∑ γ, cmp X Y α γ β * (cmp X Y α γ β)ᴴ = 1
  read_tensor : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') α γ β,
    read (f ⊗ₘ g) α β * cmp X X' α γ β = cmp Y Y' α γ β * (read f α γ ⊗ₖ read g γ β)
  cmpL_eq : ∀ (X Y : C) α β, cmpL X Y α β = cmp X Y α α β
  cmpR_eq : ∀ (X Y : C) α β, cmpR X Y α β = cmp X Y α β β

attribute [instance] BlockReading.ptFin BlockReading.ptDec BlockReading.fin BlockReading.dec

namespace BlockReading

variable {d : MonoidalDagger C} (B : BlockReading d)

/-- The block reading of `f ▷ Z` for neutral `X`, `Y` is the Kronecker product of the reading of
    `f` with the identity, conjugated by the left comparisons. -/
theorem read_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) (hX : B.neutral X) (hY : B.neutral Y)
    (α β : B.Pt) : B.read (f ▷ Z) α β =
      B.cmpL Y Z α β * (B.read f α α ⊗ₖ (1 : Matrix (B.idx Z α β) (B.idx Z α β) ℂ)) *
        (B.cmpL X Z α β)ᴴ := by
  rw [← MonoidalCategory.tensorHom_id, B.read_tensorL _ _ hX hY, B.read_id]

/-- The block reading of `X ◁ g` for neutral `X` is the Kronecker product of the identity with the
    reading of `g`, conjugated by the left comparisons. -/
theorem read_whiskerLeft (X : C) {Y Z : C} (g : Y ⟶ Z) (hX : B.neutral X) (α β : B.Pt) :
    B.read (X ◁ g) α β =
      B.cmpL X Z α β * ((1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) ⊗ₖ B.read g α β) *
        (B.cmpL X Y α β)ᴴ := by
  rw [← MonoidalCategory.id_tensorHom, B.read_tensorL _ _ hX hX, B.read_id]

/-- The block reading of `X ◁ g` for neutral `Y`, `Z`, through the right comparisons. -/
theorem read_whiskerLeftR (X : C) {Y Z : C} (g : Y ⟶ Z) (hY : B.neutral Y) (hZ : B.neutral Z)
    (α β : B.Pt) : B.read (X ◁ g) α β =
      B.cmpR X Z α β * ((1 : Matrix (B.idx X α β) (B.idx X α β) ℂ) ⊗ₖ B.read g β β) *
        (B.cmpR X Y α β)ᴴ := by
  rw [← MonoidalCategory.id_tensorHom, B.read_tensorR _ _ hY hZ, B.read_id]

/-- The reassociation matrix is a coisometry. -/
theorem assocMat_mul_adjoint (A E F : Type) [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] : assocMat A E F * (assocMat A E F)ᴴ = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [assocMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff, Equiv.prodAssoc_symm_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha, hb, hc, ite_and, apply_ite (starRingEnd ℂ), eq_comm]

/-- The product of a Frobenius algebra on a neutral object, read at a point. -/
def readMulA (A : FrobeniusAlgebra d) (α : B.Pt) :
    Matrix (B.idx A.obj α α) (B.idx A.obj α α × B.idx A.obj α α) ℂ :=
  B.read A.mul α α * B.cmpL A.obj A.obj α α

/-- The unit of a Frobenius algebra, read at a point. -/
def readUnitA (A : FrobeniusAlgebra d) (α : B.Pt) : Matrix (B.idx A.obj α α) Unit ℂ :=
  B.read A.unit α α * Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ))

end BlockReading

section Frobenius

variable {A' E' : Type} [Fintype A'] [DecidableEq A'] [Fintype E'] [DecidableEq E']

/-- A Kronecker product with the identity, times the adjoint of the left unit placement, inserts a
    left unit. -/
theorem kron_mul_unitCol (ru : Matrix A' E' ℂ) (L : Matrix A' (E' × A') ℂ)
    (hL : L = Matrix.of fun x p => if p.2 = x then (1 : ℂ) else 0) :
    (ru ⊗ₖ (1 : Matrix A' A' ℂ)) * Lᴴ =
      insertLeftUnit (ru * Matrix.of (fun (_ : E') (_ : Unit) => (1 : ℂ))) := by
  subst hL
  ext ⟨h, y⟩ x
  simp only [insertLeftUnit, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.submatrix_apply, id, mul_one]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- A Kronecker product with the identity, times the adjoint of the right unit placement, inserts a
    right unit. -/
theorem unitCol_kron_mul (ru : Matrix A' E' ℂ) (L : Matrix A' (A' × E') ℂ)
    (hL : L = Matrix.of fun x p => if p.1 = x then (1 : ℂ) else 0) :
    ((1 : Matrix A' A' ℂ) ⊗ₖ ru) * Lᴴ =
      insertRightUnit (ru * Matrix.of (fun (_ : E') (_ : Unit) => (1 : ℂ))) := by
  subst hL
  ext ⟨y, h⟩ x
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.submatrix_apply, id]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- Multiplying the first pair of a triple is `m ⊗ₖ 1` after reassociation. -/
theorem multiplyFirstPair_eq (m : Matrix A' (A' × A') ℂ) :
    multiplyFirstPair m = (m ⊗ₖ (1 : Matrix A' A' ℂ)) * (assocMat A' A' A')ᴴ := by
  ext i ⟨a, b, c⟩
  simp only [multiplyFirstPair, Matrix.submatrix_apply, id, Matrix.mul_apply,
    Matrix.conjTranspose_apply, assocMat, Matrix.of_apply, Equiv.prodAssoc_symm_apply]
  rw [Finset.sum_eq_single ((a, b), c)]
  · simp
  · intro q _ hq; simp [hq]
  · simp

end Frobenius

section Placements

variable {A E F A' E' F' : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype A'] [DecidableEq A'] [Fintype E'] [DecidableEq E']
  [Fintype F'] [DecidableEq F']

/-- Reindexing by the inverse associativity equivalences is conjugation by the reassociation
    matrices. -/
theorem submatrix_assoc_symm (M : Matrix ((A × E) × F) ((A' × E') × F') ℂ) :
    M.submatrix (Equiv.prodAssoc A E F).symm (Equiv.prodAssoc A' E' F').symm =
      assocMat A E F * M * (assocMat A' E' F')ᴴ := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, assocMat, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

/-- Reindexing the columns by the associativity equivalence is multiplication by the reassociation
    matrix. -/
theorem submatrix_id_assoc (M : Matrix A' (A × (E × F)) ℂ) :
    M.submatrix id (Equiv.prodAssoc A E F) = M * assocMat A E F := by
  ext p q
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, assocMat, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.prodAssoc A E F q)]
  · simp
  · intro r _ hr
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, Equiv.apply_symm_apply]) hr
  · simp

end Placements

/-- The successive cable passage written as a product of reassociations and Kronecker products. -/
theorem successive_eq_assocMat {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] [Fintype V] [DecidableEq V] (l : Matrix (Y × U) (U × Y) ℂ)
    (r : Matrix (Y × V) (V × Y) ℂ) :
    successiveCablePassage l r = assocMat Y U V * (l ⊗ₖ (1 : Matrix V V ℂ)) * (assocMat U Y V)ᴴ *
      ((1 : Matrix U U ℂ) ⊗ₖ r) * assocMat U V Y := by
  rw [successiveCablePassage_eq_placements, submatrix_assoc_symm, submatrix_id_assoc]
  simp only [Matrix.mul_assoc]

section UnitPlacement

variable {Xi Yi Ii : Type} [Fintype Xi] [DecidableEq Xi] [Fintype Yi] [DecidableEq Yi] [Fintype Ii]
  [DecidableEq Ii]

/-- The column `Y → Unit × Y` inserting the unit. -/
def unitIn (Yi : Type) [DecidableEq Yi] : Matrix Yi (Unit × Yi) ℂ :=
  Matrix.of fun y p => if p.2 = y then 1 else 0

/-- Placing a left unit and contracting with the unit column gives a Kronecker product. -/
theorem unitLeft_placement (rU : Matrix Xi Ii ℂ) :
    (rU ⊗ₖ (1 : Matrix Yi Yi ℂ)) *
        (Matrix.of fun (y : Yi) (p : Ii × Yi) => if p.2 = y then (1 : ℂ) else 0)ᴴ * unitIn Yi =
      (rU * Matrix.of (fun (_ : Ii) (_ : Unit) => (1 : ℂ))) ⊗ₖ (1 : Matrix Yi Yi ℂ) := by
  ext ⟨x, y⟩ ⟨u, y'⟩
  simp only [unitIn, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite (star : ℂ → ℂ), star_one,
    star_zero, mul_ite, mul_one, mul_zero]
  by_cases h : y = y'
  · subst h; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [h, Finset.sum_ite_eq, Finset.sum_ite_eq']

end UnitPlacement

namespace BlockReading

variable {d : MonoidalDagger C} (B : BlockReading d)

/-- Cancellation of an isometry against its adjoint on the left of a product. -/
theorem iso_cancel {P Q T : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {c : Matrix P Q ℂ}
    (h : cᴴ * c = 1) (Y : Matrix Q T ℂ) : cᴴ * (c * Y) = Y := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Kronecker products multiply factorwise, in associated form. -/
theorem kron_mul_kron_assoc {P Q R S P' Q' T : Type} [Fintype Q] [Fintype S] [Fintype P']
    [Fintype Q'] (a : Matrix P Q ℂ) (b : Matrix R S ℂ) (a' : Matrix Q P' ℂ) (b' : Matrix S Q' ℂ)
    (Y : Matrix (P' × Q') T ℂ) : (a ⊗ₖ b) * ((a' ⊗ₖ b') * Y) = ((a * a') ⊗ₖ (b * b')) * Y := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

/-- **A Frobenius algebra on a neutral object, read at a point, is special dagger Frobenius.** -/
theorem frobenius_matrix (A : FrobeniusAlgebra d) (hA : B.neutral A.obj) (α : B.Pt) :
    SpecialDaggerFrobeniusMatrix (B.readMulA A α) (B.readUnitA A α) 1 := by
  have hAA := B.neutral_tensor hA hA
  have c1 := B.cmpL_iso hA A.obj α α
  have c2 := B.cmpL_coiso hA A.obj α α
  have u1 := B.cmpL_iso B.neutral_unit A.obj α α
  have r1 := B.cmpL_iso hA (𝟙_ C) α α
  have d1 := B.cmpL_iso hAA A.obj α α
  have e1 := B.cmpL_iso hA (A.obj ⊗ A.obj) α α
  have readMul_c : B.read A.mul α α = B.readMulA A α * (B.cmpL A.obj A.obj α α)ᴴ := by
    rw [readMulA, Matrix.mul_assoc, c2, Matrix.mul_one]
  have am := assocMat_mul_adjoint (B.idx A.obj α α) (B.idx A.obj α α) (B.idx A.obj α α)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- left unit
    have h := congrArg (fun f => B.read f α α) A.unit_mul
    simp only [B.read_comp, B.read_id] at h
    rw [B.read_whiskerRight _ _ B.neutral_unit hA, ← d.adjoint_leftUnitor, B.read_adjoint,
      B.read_leftUnitor, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    refine Eq.trans ?_ h
    rw [readUnitA, ← kron_mul_unitCol _ _ rfl, readMulA]
    simp only [Matrix.mul_assoc, iso_cancel u1]
  · -- right unit
    have h := congrArg (fun f => B.read f α α) A.mul_unit
    simp only [B.read_comp, B.read_id] at h
    rw [B.read_whiskerLeft _ _ hA, ← d.adjoint_rightUnitor, B.read_adjoint,
      B.read_rightUnitor, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← B.cmp_agree hA B.neutral_unit] at h
    refine Eq.trans ?_ h
    rw [readUnitA, ← unitCol_kron_mul _ _ rfl, readMulA]
    simp only [Matrix.mul_assoc, iso_cancel r1]
  · -- associativity
    have h := congrArg (fun f => B.read f α α) A.mul_assoc
    simp only [B.read_comp] at h
    rw [B.read_whiskerRight _ _ hAA hA, B.read_whiskerLeft _ _ hA, B.read_assocL _ hA hA] at h
    have key := congrArg (fun M => M * (B.cmpL (A.obj ⊗ A.obj) A.obj α α *
      ((B.cmpL A.obj A.obj α α) ⊗ₖ (1 : Matrix (B.idx A.obj α α) (B.idx A.obj α α) ℂ)) *
        (assocMat _ _ _)ᴴ)) h
    simp only [readMul_c, Matrix.mul_assoc, iso_cancel c1, iso_cancel d1, iso_cancel e1,
      kron_mul_kron_assoc, Matrix.one_mul, Matrix.mul_one, c1, Matrix.one_kronecker_one, am] at key
    rw [multiplyFirstPair_eq, ← Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using key
  · -- special
    have h := congrArg (fun f => B.read f α α) A.special
    simp only [B.read_comp, B.read_id, B.read_adjoint] at h
    rw [readMulA, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B.cmpL _ _ α α),
      c2, Matrix.one_mul, h]
  · -- Frobenius
    have h := congrArg (fun f => B.read f α α) A.frobenius
    simp only [B.read_comp] at h
    rw [B.read_whiskerRight _ _ hAA hA, B.read_whiskerLeft _ _ hA, ← d.adjoint_associator,
      B.read_adjoint, B.read_assocL _ hA hA, B.read_adjoint] at h
    have key := congrArg (fun M => (B.cmpL A.obj A.obj α α)ᴴ * M * B.cmpL A.obj A.obj α α) h
    simp only [readMul_c, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc,
      iso_cancel c1, iso_cancel d1, iso_cancel e1, kron_mul_kron_assoc,
      Matrix.mul_one, c1] at key
    rw [multiplyFirstPair_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simpa only [Matrix.mul_assoc, Matrix.conjTranspose_mul] using key.symm

end BlockReading

section AssocMat

variable {A E F A' E' F' T : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype A'] [DecidableEq A'] [Fintype E'] [DecidableEq E']
  [Fintype F'] [DecidableEq F']

/-- The reassociation matrix is an isometry. -/
theorem assocMat_adjoint_mul : (assocMat A E F)ᴴ * assocMat A E F = 1 := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [assocMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff, Equiv.prodAssoc_symm_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha, hb, hc, ite_and, apply_ite (starRingEnd ℂ)]

/-- The reassociation matrix cancels against its adjoint. -/
theorem assocMat_cancel (Y : Matrix ((A × E) × F) T ℂ) :
    (assocMat A E F)ᴴ * (assocMat A E F * Y) = Y := by
  rw [← Matrix.mul_assoc, assocMat_adjoint_mul, Matrix.one_mul]

/-- Naturality of the reassociation. -/
theorem kron_assocMat (a : Matrix A' A ℂ) (b : Matrix E' E ℂ) (c : Matrix F' F ℂ) :
    (a ⊗ₖ (b ⊗ₖ c)) * assocMat A E F = assocMat A' E' F' * ((a ⊗ₖ b) ⊗ₖ c) := by
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp only [assocMat, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single y']
    · rw [Finset.sum_eq_single z']
      · rw [Finset.sum_eq_single x, Finset.sum_eq_single y, Finset.sum_eq_single z]
        · simp [mul_assoc]
        all_goals (intros; simp_all)
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

end AssocMat

end SymPlGH.Evaluation.Odd.Codes
