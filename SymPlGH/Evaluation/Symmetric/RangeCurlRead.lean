module

public import SymPlGH.Decision.Spaces.CurlTrace
public import SymPlGH.Evaluation.Structural.RangeRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The curl of a range as a partial trace

See Section 17. On the ranges of a typed family
the right curl of a crossing with a cup and a cap reads as the partial trace of the crossing
against the pairing of the cup and the cap (`TypedFamily.rread_rightTensorCurl`). The native cup
of a range `(X, p)` has Gram matrix `p` (`cupGram_native`), so the curl of a range with its native
cup and the adjoint cap is the partial trace of its crossing (`TypedFamily.rread_rangeCurl`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents
open scoped Matrix Kronecker
open OrderedCoordinateMatrix

/-- The native cup restricted to a self-adjoint idempotent `P` and its transpose has Gram
matrix `P`. -/
theorem cupGram_native {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (P : Matrix I I ℂ) (idem : P * P = P) (self : Pᴴ = P) :
    cupGram ((P ⊗ₖ Matrix.of fun a b => P (e.symm b) (e.symm a)) * coevM e) = P := by
  have v : ∀ m d, ((P ⊗ₖ Matrix.of fun a b => P (e.symm b) (e.symm a)) * coevM e) (m, d) () =
      P m (e.symm d) := by
    intro m d
    have h := congrFun (congrFun idem m) (e.symm d)
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (e x)]
    · simp [coevM, Matrix.kroneckerMap_apply]
    · intro y _ hy
      simp [coevM, Ne.symm hy]
    · simp
  ext m b
  rw [cupGram_apply]
  simp only [v]
  have h := congrFun (congrFun idem m) b
  rw [Matrix.mul_apply] at h
  rw [← h, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs := congrFun (congrFun self (e.symm x)) b
  rw [Matrix.conjTranspose_apply] at hs
  rw [← hs]

namespace TypedFamily

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- **The curl of ranges is a partial trace** of the crossing against the pairing of the cup and
the cap. -/
theorem rread_rightTensorCurl {X D : Φ.Ranges} (c : 𝟙_ Φ.Ranges ⟶ X ⊗ D) (k : X ⊗ D ⟶ 𝟙_ Φ.Ranges)
    (B : X ⊗ X ⟶ X ⊗ X) :
    Φ.rread (rightTensorCurl c k B) =
      secondTrace (@id (Matrix (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word)
          (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word) ℂ) (Φ.rread B) *
        ((1 : Matrix (Word.Index F₁.dim X.obj.X.word) (Word.Index F₁.dim X.obj.X.word) ℂ) ⊗ₖ
          cupCapPairing (J := Word.Index F₁.dim X.obj.X.word) (D := Word.Index F₁.dim D.obj.X.word)
            (Φ.rread c) (Φ.rread k))) := by
  have h1 := fullSubcategory_rightTensorCurl_hom Φ.rangeProperty c k B
  have h2 := IdempotentCompletion.rightTensorCurl_f (C := Obj F₁) c.hom k.hom B.hom
  have h3 := Obj.read_rightTensorCurl c.hom.f k.hom.f B.hom.f
  unfold TypedFamily.rread
  rw [h1]
  exact (congrArg Obj.read h2).trans h3

/-- The native cup of a range has Gram matrix its projection. -/
theorem cupGram_rread_coevaluation (X : Φ.Ranges) :
    cupGram (J := Word.Index F₁.dim X.obj.X.word) (D := Word.Index F₁.dim (Xᘁ).obj.X.word)
      (Φ.rread (η_ X Xᘁ)) = Obj.read X.obj.p := by
  let _ := Φ.rigidObj
  change cupGram ((Obj.read X.obj.p ⊗ₖ Obj.read ((X.obj.p)ᘁ)) *
    coevM (Φ.duals.equiv X.obj.X.word) * (1 : Matrix Unit Unit ℂ)) = _
  rw [Matrix.mul_one, Obj.read_letterMate]
  exact cupGram_native _ _ (congrArg Obj.read X.obj.idem) (congrArg Obj.read X.property)

/-- **A curl through a cup whose Gram matrix is the projection is the partial trace of the
crossing.** -/
theorem rread_curl_of_cupGram {X D : Φ.Ranges} (c : 𝟙_ Φ.Ranges ⟶ X ⊗ D)
    (gram : cupGram (J := Word.Index F₁.dim X.obj.X.word) (D := Word.Index F₁.dim D.obj.X.word)
      (Φ.rread c) = Obj.read X.obj.p) (B : X ⊗ X ⟶ X ⊗ X) :
    Φ.rread (rightTensorCurl c (Φ.rangeDagger.adjoint c) B) =
      secondTrace (@id (Matrix (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word)
          (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word) ℂ) (Φ.rread B)) := by
  rw [rread_rightTensorCurl, rread_adjoint]
  change secondTrace (_ * ((1 : Matrix (Word.Index F₁.dim X.obj.X.word) _ ℂ) ⊗ₖ
    cupGram (Φ.rread c))) = _
  rw [gram]
  congr 1
  have hB : Φ.rread B = Φ.rread B * Obj.read (X ⊗ X).obj.p := by
    unfold TypedFamily.rread
    conv_lhs => rw [← Karoubi.p_comp B.hom]
    exact Obj.read_comp _ _
  have hB' : @id (Matrix (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word)
      (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word) ℂ) (Φ.rread B) =
      @id (Matrix (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word)
        (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word) ℂ) (Φ.rread B) *
        (Obj.read X.obj.p ⊗ₖ Obj.read X.obj.p) := hB
  conv_lhs => rw [hB']
  have hp : Obj.read X.obj.p * Obj.read X.obj.p = Obj.read X.obj.p :=
    (Obj.read_comp X.obj.p X.obj.p).symm.trans (congrArg Obj.read X.obj.idem)
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hp]
  exact hB'.symm

/-- **The curl of a range with its native cup and the adjoint cap is the partial trace of the
crossing.** -/
theorem rread_rangeCurl (X : Φ.Ranges) (B : X ⊗ X ⟶ X ⊗ X) :
    Φ.rread (rightTensorCurl (η_ X Xᘁ) (Φ.rangeDagger.adjoint (η_ X Xᘁ)) B) =
      secondTrace (@id (Matrix (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word)
          (Word.Index F₁.dim X.obj.X.word × Word.Index F₁.dim X.obj.X.word) ℂ) (Φ.rread B)) :=
  rread_curl_of_cupGram _ (cupGram_rread_coevaluation X) B

end TypedFamily

end SymPlGH.Decision.Spaces
