module

public import SymPlGH.Evaluation.Structural.OpenedCopy

/-!
# The native self-duality of the strand

See Lemma 17.15. The native cup `Σ e_i ⊗ σ e_i` of the
strand (`strandCup`) and its native cap (`strandCap`) are maps of ranges satisfying both snake
identities (`strandCup_snake_right`, `strandCup_snake_left`); so the strand is self-dual in the
ranges and, through the inclusion and the quotient, on every unit component of the first opening
(`strandPairingC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open Matrix OrderedCoordinateMatrix
open scoped Kronecker

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- The native cap of the strand as a map of ranges. -/
def strandCap : Φ.strandRange ⊗ Φ.strandRange ⟶ 𝟙_ Φ.Ranges :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.tensor (.letter ()) (.letter ())⟩) (Y := ⟨.empty⟩) _ (Φ.duals.ev_mem ()), by
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _ = _
      rw [tensorHom_id, id_whiskerRight]
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

variable {Φ}

/-- The strand range projection reads as the identity. -/
theorem strand_read_one : Obj.read Φ.strandRange.obj.p = 1 := rfl

/-- The unit range projection reads as the identity. -/
theorem unit_read_one : Obj.read (𝟙_ Φ.Ranges).obj.p = 1 := rfl

/-- The range projection of a tensor product reads as the Kronecker product. -/
theorem read_p_tensor (X Y : Φ.Ranges) :
    Obj.read (X ⊗ Y).obj.p = Obj.read X.obj.p ⊗ₖ Obj.read Y.obj.p := rfl

/-- The reading of the right unitor is the range projection of `X ⊗ 𝟙` followed by the right unitor
    of the underlying words. -/
theorem rread_rightUnitor_hom (X : Φ.Ranges) :
    Φ.rread (ρ_ X).hom = Obj.read ((X ⊗ 𝟙_ Φ.Ranges).obj.p ≫ (ρ_ X.obj.X).hom) := rfl

/-- The reading of the inverse right unitor is the range projection of `X` followed by the inverse
    right unitor of the underlying words. -/
theorem rread_rightUnitor_inv (X : Φ.Ranges) :
    Φ.rread (ρ_ X).inv = Obj.read (X.obj.p ≫ (ρ_ X.obj.X).inv) := rfl

/-- The snake on the right. -/
theorem strandCup_snake_right :
    Φ.strandRange ◁ strandCup Φ ≫ (α_ _ _ _).inv ≫ strandCap Φ ▷ Φ.strandRange =
      (ρ_ Φ.strandRange).hom ≫ (λ_ Φ.strandRange).inv := by
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_inv, TypedFamily.rread_leftUnitor_inv, rread_rightUnitor_hom,
    Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one, one_kronecker_one,
    Matrix.mul_one, Matrix.one_mul, Obj.read_leftUnitor_inv, Obj.read_rightUnitor_hom,
    Obj.read_associator_inv]
  erw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  exact snake_right (Φ.duals.pair ())

/-- The snake on the left. -/
theorem strandCup_snake_left :
    strandCup Φ ▷ Φ.strandRange ≫ (α_ _ _ _).hom ≫ Φ.strandRange ◁ strandCap Φ =
      (λ_ Φ.strandRange).hom ≫ (ρ_ Φ.strandRange).inv := by
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_hom, TypedFamily.rread_leftUnitor_hom, rread_rightUnitor_inv,
    Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one, one_kronecker_one,
    Matrix.mul_one, Matrix.one_mul, Obj.read_leftUnitor_hom, Obj.read_rightUnitor_inv,
    Obj.read_associator_hom]
  erw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  exact snake_left (Φ.duals.pair ())

/-- The strand is self-dual in the ranges. -/
@[instance_reducible]
def strandPairing : ExactPairing Φ.strandRange Φ.strandRange where
  coevaluation' := strandCup Φ
  evaluation' := strandCap Φ
  coevaluation_evaluation' := strandCup_snake_right
  evaluation_coevaluation' := strandCup_snake_left

end SymPlGH.Evaluation.Symmetric
