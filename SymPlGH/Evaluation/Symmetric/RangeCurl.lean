module

public import SymPlGH.Evaluation.Symmetric.Ranges
public import SymPlGH.Tensor.Symmetry.KaroubiMates
public import SymPlGH.Tensor.Symmetry.CurlNatural
public import SymPlGH.Tensor.Symmetry.ProjectionCurl
public import SymPlGH.Tensor.Symmetry.CurlBalance
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The curl of the ranges of a typed family

See Section 43 (the mate of a projection is idempotent) and Theorem 13.32. On
the self-adjoint ranges of words with native letter duals, mates commute with the conjugate
transpose (`TypedFamily.range_adjoint_rightAdjointMate`): the mate of a range arrow is the
transpose of its underlying matrix in the paired coordinates. Hence the curl of a range with its
cup and the adjoint cap, through the passage, is natural (`TypedFamily.range_curl_natural`).
-/

noncomputable section

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

/-- The nested coordinate cup, factored through the associators and the inner cup. -/
theorem nested_coev_factor {IX IY JY JX : Type} [Fintype IX] [Fintype IY] [Fintype JY]
    [Fintype JX] [DecidableEq IX] [DecidableEq IY] [DecidableEq JY] [DecidableEq JX]
    (σX : IX ≃ JX) (σY : IY ≃ JY) :
    coevM ((Equiv.prodComm IX IY).trans (σY.prodCongr σX)) =
      (ofEquiv (Equiv.prodAssoc (IX × IY) JY JX) :
          Matrix ((IX × IY) × (JY × JX)) (((IX × IY) × JY) × JX) ℂ) *
        (ofEquiv (Equiv.prodAssoc IX IY JY).symm ⊗ₖ (1 : Matrix JX JX ℂ)) *
        (ofEquiv (Equiv.prodAssoc IX (IY × JY) JX).symm) *
        ((1 : Matrix IX IX ℂ) ⊗ₖ (coevM σY ⊗ₖ (1 : Matrix JX JX ℂ))) *
        ((1 : Matrix IX IX ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd JX Unit).symm) *
        coevM σX := by
  have a : (ofEquiv (Equiv.prodAssoc (IX × IY) JY JX) :
        Matrix ((IX × IY) × (JY × JX)) (((IX × IY) × JY) × JX) ℂ) *
      (ofEquiv (Equiv.prodAssoc IX IY JY).symm ⊗ₖ (1 : Matrix JX JX ℂ)) *
      (ofEquiv (Equiv.prodAssoc IX (IY × JY) JX).symm) =
      ofEquiv (((Equiv.refl IX).prodCongr (Equiv.prodAssoc IY JY JX)).trans
        (Equiv.prodAssoc IX IY (JY × JX)).symm) := by
    rw [← ofEquiv_refl, ofEquiv_prod, ofEquiv_trans, ofEquiv_trans]
    congr 1
  rw [nested_coev, a]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix IX IX ℂ) ⊗ₖ (coevM σY ⊗ₖ (1 : Matrix JX JX ℂ))),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The native cup of a tensor word is the nested cup.** -/
theorem Obj.coevaluation_tensor {L : Type} {F : Alphabet L} (D : LetterDuals F) (X Y : Obj F) :
    letI := Obj.rigidOfLetterDuals D
    η_ (X ⊗ Y) (X ⊗ Y)ᘁ = Tensor.Symmetry.nestCup (η_ X Xᘁ) (η_ Y Yᘁ) := by
  let _ := Obj.rigidOfLetterDuals D
  apply Obj.read_injective
  simp only [Tensor.Symmetry.nestCup, Obj.read_comp, Obj.read_whiskerLeft, Obj.read_whiskerRight,
    Obj.read_associator_hom, Obj.read_associator_inv, Obj.read_leftUnitor_inv]
  exact nested_coev_factor (D.equiv X.word) (D.equiv Y.word)

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- **Mates commute with the conjugate transpose on the ranges.** -/
theorem TypedFamily.range_adjoint_rightAdjointMate {X Y : Φ.Ranges} (f : X ⟶ Y) :
    Φ.rangeDagger.adjoint (fᘁ) = (Φ.rangeDagger.adjoint f)ᘁ :=
  letI := Φ.rigidObj
  Tensor.Symmetry.daggerKaroubi_adjoint_rightAdjointMate (Obj.monoidalDagger F₁) Φ.range_dual
    (fun g => Obj.adjoint_letterMate Φ.duals g) f

/-- **The curl of the ranges is natural.** -/
theorem TypedFamily.range_curl_natural {X Y : Φ.Ranges} (f : X ⟶ Y) :
    f ≫ rightTensorCurl (η_ Y Yᘁ) (Φ.rangeDagger.adjoint (η_ Y Yᘁ)) (β_ Y Y).hom =
      rightTensorCurl (η_ X Xᘁ) (Φ.rangeDagger.adjoint (η_ X Xᘁ)) (β_ X X).hom ≫ f :=
  Tensor.Symmetry.rightTensorCurl_natural Φ.rangeDagger (Φ.range_adjoint_rightAdjointMate) f

/-- **The curl of the words is balanced.** -/
theorem TypedFamily.obj_curl_balanced (X Y : Obj F₁) :
    letI := Φ.rigidObj
    letI := Φ.braidedObj
    rightTensorCurl (η_ (X ⊗ Y) (X ⊗ Y)ᘁ) ((Obj.monoidalDagger F₁).adjoint (η_ (X ⊗ Y) (X ⊗ Y)ᘁ))
        (β_ (X ⊗ Y) (X ⊗ Y)).hom =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
        (rightTensorCurl (η_ X Xᘁ) ((Obj.monoidalDagger F₁).adjoint (η_ X Xᘁ)) (β_ X X).hom ⊗ₘ
          rightTensorCurl (η_ Y Yᘁ) ((Obj.monoidalDagger F₁).adjoint (η_ Y Yᘁ)) (β_ Y Y).hom) := by
  let _ := Φ.rigidObj
  let _ := Φ.braidedObj
  have e := Obj.coevaluation_tensor Φ.duals X Y
  have h := congrArg (fun c : 𝟙_ (Obj F₁) ⟶ (X ⊗ Y) ⊗ (Yᘁ ⊗ Xᘁ) =>
    rightTensorCurl c ((Obj.monoidalDagger F₁).adjoint c) (β_ (X ⊗ Y) (X ⊗ Y)).hom) e
  refine h.trans ?_
  rw [Tensor.Symmetry.adjoint_nestCup, Tensor.Symmetry.rightTensorCurl_nest]

/-- **The curl of the words is natural.** -/
theorem TypedFamily.obj_curl_natural {X Y : Obj F₁} (f : X ⟶ Y) :
    letI := Φ.rigidObj
    letI := Φ.braidedObj
    f ≫ rightTensorCurl (η_ Y Yᘁ) ((Obj.monoidalDagger F₁).adjoint (η_ Y Yᘁ)) (β_ Y Y).hom =
      rightTensorCurl (η_ X Xᘁ) ((Obj.monoidalDagger F₁).adjoint (η_ X Xᘁ)) (β_ X X).hom ≫ f :=
  letI := Φ.rigidObj
  letI := Φ.braidedObj
  Tensor.Symmetry.rightTensorCurl_natural (Obj.monoidalDagger F₁)
    (fun g => Obj.adjoint_letterMate Φ.duals g) f

/-- **The curl of the ranges is balanced.** -/
theorem TypedFamily.range_curl_balanced (P Q : Φ.Ranges) :
    rightTensorCurl (η_ (P ⊗ Q) (P ⊗ Q)ᘁ) (Φ.rangeDagger.adjoint (η_ (P ⊗ Q) (P ⊗ Q)ᘁ))
        (β_ (P ⊗ Q) (P ⊗ Q)).hom =
      ((β_ P Q).hom ≫ (β_ Q P).hom) ≫
        (rightTensorCurl (η_ P Pᘁ) (Φ.rangeDagger.adjoint (η_ P Pᘁ)) (β_ P P).hom ⊗ₘ
          rightTensorCurl (η_ Q Qᘁ) (Φ.rangeDagger.adjoint (η_ Q Qᘁ)) (β_ Q Q).hom) :=
  letI := Φ.rigidObj
  letI := Φ.braidedObj
  Tensor.Symmetry.projectionCurl_balanced (Obj.monoidalDagger F₁) Φ.range_dual
    (fun g => Φ.obj_curl_natural g) (fun X Y => Φ.obj_curl_balanced X Y) P Q

end SymPlGH.Decision.Spaces
