module

public import SymPlGH.Evaluation.Structural.RangeRead
public import SymPlGH.Evaluation.Structural.StrandPairing
public import SymPlGH.Evaluation.Structural.OpenedCopy

/-!
# The Frobenius law and the counit of the code range

Lemma 17.6 (the code is a special commutative Frobenius algebra), as
identities of maps of ranges, from the matrix identities of the code opening input: the coproduct
`Δ = μ†` satisfies `μ Δ = (Δ ⊗ 1) α (1 ⊗ μ)` (`mulRange_frobenius`, the adjoint of
`CodeOpeningInput.frobenius`), and `ε = η†` is a counit of `Δ` on the right
(`mulRange_counit`, the adjoint of `CodeOpeningInput.mul_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} (Kin : Structural.CodeOpeningInput Φ.passage)

/-- The range reading of the range multiplication is the code multiplication. -/
theorem rread_mulRange : Φ.rread (mulRange Φ Kin) = Kin.mul := rfl

/-- The range reading of the range unit is the code unit. -/
theorem rread_unitRange : Φ.rread (unitRange Φ Kin) = Kin.unit := rfl

/-- The projection of the code range reads as the code projection. -/
theorem read_codeRange_p : Obj.read (codeRange Φ Kin).obj.p = Kin.code := rfl

/-- The code multiplication absorbs the code projection on both inputs. -/
theorem code_mul_ext :
    Kin.mul * (Kin.code ⊗ₖ Kin.code) = Kin.mul := by
  have h := Kin.mul_support
  calc Kin.mul * (Kin.code ⊗ₖ Kin.code)
      = Kin.code * Kin.mul * (Kin.code ⊗ₖ Kin.code) * (Kin.code ⊗ₖ Kin.code) := by rw [h]
    _ = Kin.mul := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Kin.code_idem, h]

/-- The code multiplication satisfies the Frobenius relation, in matrices. -/
theorem codeFrobenius_matrix :
    Kin.mulᴴ * Kin.mul =
      (Kin.code ⊗ₖ Kin.mul) * (ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim Structural.pair)
        (Word.Index F₁.dim Structural.pair) (Word.Index F₁.dim Structural.pair)) *
          ((Kin.code ⊗ₖ Kin.code) ⊗ₖ Kin.code)) * (Kin.mulᴴ ⊗ₖ Kin.code) := by
  have hf := congrArg Matrix.conjTranspose Kin.frobenius
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Kin.code_adjoint,
    Matrix.conjTranspose_conjTranspose, ofEquiv_adj, Equiv.symm_symm] at hf
  have hm : ((Kin.code ⊗ₖ Kin.code) ⊗ₖ Kin.code) * (Kin.mulᴴ ⊗ₖ Kin.code) = Kin.mulᴴ ⊗ₖ Kin.code := by
    rw [← mul_kronecker_mul, Kin.code_idem]
    congr 1
    have := congrArg Matrix.conjTranspose (code_mul_ext Kin)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Kin.code_adjoint] using this
  rw [← hf, Matrix.mul_assoc, Matrix.mul_assoc, hm]

/-- **The Frobenius law of the code range**: `μ ≫ Δ = (Δ ▷ K) ≫ α ≫ (K ◁ μ)`. -/
theorem mulRange_frobenius :
    mulRange Φ Kin ≫ Φ.rangeDagger.adjoint (mulRange Φ Kin) =
      (Φ.rangeDagger.adjoint (mulRange Φ Kin) ▷ codeRange Φ Kin) ≫
        (α_ (codeRange Φ Kin) (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫
          (codeRange Φ Kin ◁ mulRange Φ Kin) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_adjoint, TypedFamily.rread_whiskerRight, TypedFamily.rread_whiskerLeft,
    TypedFamily.rread_associator_hom, Obj.read_comp, Obj.read_associator_hom, TypedFamily.rread_adjoint,
    rread_mulRange, read_codeRange_p]
  exact codeFrobenius_matrix Kin

/-- The code comultiplication is counital, in matrices. -/
theorem codeCounit_matrix :
    (ofEquiv (Equiv.prodUnique (Word.Index F₁.dim Structural.pair) Unit) *
        (Kin.code ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (Kin.code ⊗ₖ Kin.unitᴴ) * Kin.mulᴴ = Kin.code := by
  have hu := congrArg Matrix.conjTranspose Kin.mul_unit
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Kin.code_adjoint,
    ofEquiv_adj, Equiv.symm_symm] at hu
  rw [Matrix.mul_assoc (ofEquiv _), ← mul_kronecker_mul, Kin.code_idem, Matrix.one_mul,
    Matrix.mul_assoc]
  exact hu

/-- **The counit of the code range**: `Δ ≫ (K ◁ ε) ≫ ρ = 𝟙`. -/
theorem mulRange_counit :
    Φ.rangeDagger.adjoint (mulRange Φ Kin) ≫
        (codeRange Φ Kin ◁ Φ.rangeDagger.adjoint (unitRange Φ Kin)) ≫ (ρ_ (codeRange Φ Kin)).hom =
      𝟙 (codeRange Φ Kin) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_adjoint,
    TypedFamily.rread_whiskerLeft, TypedFamily.rread_adjoint, rread_mulRange, rread_unitRange,
    TypedFamily.rread_id, read_codeRange_p]
  exact codeCounit_matrix Kin

/-- The adjoint copy with the all-ones vector on one input is the identity. -/
theorem copy_unit_matrix (m : ℕ) :
    (copyMatrix (Fin m))ᴴ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (Matrix.of fun (_ : Fin m) (_ : Unit) => (1 : ℂ))) *
        (ofEquiv (Equiv.prodUnique (Fin m) Unit).symm * (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [Matrix.mul_one]
  ext i j
  simp [Matrix.mul_apply, ofEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, copyMatrix, Matrix.conjTranspose_apply, ite_and]

/-- **The unit of the product of the strand**: `ρ⁻¹ ≫ (1 ◁ η) ≫ COPY† = 𝟙`. -/
theorem strandProduct_unit (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ())) :
    (ρ_ Φ.strandRange).inv ≫ (Φ.strandRange ◁ strandUnit Φ unit_mem) ≫
      Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) = 𝟙 Φ.strandRange := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft,
    TypedFamily.rread_adjoint, TypedFamily.rread_id, rread_rightUnitor_inv, Obj.read_comp,
    Obj.read_rightUnitor_inv]
  have h1 : Φ.rread (strandCopy Φ copy_mem) = copyMatrix (Fin (F₁.dim ())) := rfl
  have h2 : Φ.rread (strandUnit Φ unit_mem) = Matrix.of fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ) := rfl
  rw [h1, h2]
  exact copy_unit_matrix (F₁.dim ())

/-- The adjoint copy is coassociative. -/
theorem copy_assoc_matrix (m : ℕ) :
    (copyMatrix (Fin m))ᴴ * ((copyMatrix (Fin m))ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m)).symm =
      (copyMatrix (Fin m))ᴴ * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (copyMatrix (Fin m))ᴴ) := by
  have h := congrArg Matrix.conjTranspose (copyMatrix_coassoc_assoc (Fin m))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ofEquiv_adj] at h
  exact h

/-- **The product of the strand is associative**: `α⁻¹ ≫ (COPY† ▷ 1) ≫ COPY† = (1 ◁ COPY†) ≫ COPY†`. -/
theorem strandProduct_assoc (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    (α_ Φ.strandRange Φ.strandRange Φ.strandRange).inv ≫
        (Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) ▷ Φ.strandRange) ≫
          Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) =
      (Φ.strandRange ◁ Φ.rangeDagger.adjoint (strandCopy Φ copy_mem)) ≫
        Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_whiskerLeft, TypedFamily.rread_adjoint,
    TypedFamily.rread_associator_inv, Obj.read_comp, Obj.read_associator_inv]
  have h1 : Φ.rread (strandCopy Φ copy_mem) = copyMatrix (Fin (F₁.dim ())) := rfl
  rw [h1]
  have h3 : Obj.read Φ.strandRange.obj.p = 1 := rfl
  have h4 : Obj.read (Φ.strandRange ⊗ (Φ.strandRange ⊗ Φ.strandRange)).obj.p = 1 := by
    change Obj.read Φ.strandRange.obj.p ⊗ₖ (Obj.read Φ.strandRange.obj.p ⊗ₖ
      Obj.read Φ.strandRange.obj.p) = 1
    rw [h3, one_kronecker_one, one_kronecker_one]
  rw [h3, h4]
  erw [Matrix.mul_one]
  exact copy_assoc_matrix (F₁.dim ())

end SymPlGH.Evaluation.Symmetric
