module

public import SymPlGH.Decision.Spaces.Concrete
public import SymPlGH.Core.IdempotentCompletionMonoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import SymPlGH.Literature.RightTensorCurl

/-!
# The right curl of generated maps as a partial trace

Section 17 (its curl and
partition-tensor calculation gives the even code category and the finite regular algebra) and Section 13 (the curl
`(1 ⊗ s^*)(c ⊗ 1)(1 ⊗ s)` of a cup and a cap).

For generated maps of words the right curl of a crossing `B` on `X ⊗ X`, taken with a cup `c`
and a cap `k` on `X ⊗ D`, is the partial trace over the second factor of `B` composed with the
pairing `Q(m, b) = ∑_d c(m, d) k(b, d)` on that factor (`read_rightTensorCurl`). When the cap is
the adjoint of the cup the pairing is the Gram matrix of the cup (`cupGram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix

/-- The partial trace over the second factor. -/
def secondTrace {I J : Type*} [Fintype J] (M : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ m, M (i, m) (j, m)

/-- The pairing of a cup and a cap on their first factor. -/
def cupCapPairing {J D : Type*} [Fintype D] (c : Matrix (J × D) Unit ℂ) (k : Matrix Unit (J × D) ℂ) :
    Matrix J J ℂ :=
  Matrix.of fun m b => ∑ d, c (m, d) () * k () (b, d)

/-- The Gram matrix of a cup: the pairing with its adjoint. -/
def cupGram {J D : Type*} [Fintype D] (c : Matrix (J × D) Unit ℂ) : Matrix J J ℂ :=
  cupCapPairing c cᴴ

/-- The Gram matrix of a cup at `(m, b)` is `∑_d c(m, d) c̄(b, d)`. -/
theorem cupGram_apply {J D : Type*} [Fintype D] (c : Matrix (J × D) Unit ℂ) (m b : J) :
    cupGram c m b = ∑ d, c (m, d) () * star (c (b, d) ()) := rfl

/-- The matrix form of the right curl: a partial trace. -/
theorem curl_matrix {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (M : Matrix (I × I) (I × I) ℂ) (c : Matrix (I × D) Unit ℂ) (k : Matrix Unit (I × D) ℂ) :
    ofEquiv (Equiv.prodUnique I Unit) * ((1 : Matrix I I ℂ) ⊗ₖ k) *
        ofEquiv (Equiv.prodAssoc I I D) * (M ⊗ₖ (1 : Matrix D D ℂ)) *
        ofEquiv (Equiv.prodAssoc I I D).symm * ((1 : Matrix I I ℂ) ⊗ₖ c) *
        ofEquiv (Equiv.prodUnique I Unit).symm =
      secondTrace (M * ((1 : Matrix I I ℂ) ⊗ₖ cupCapPairing c k)) := by
  simp only [Matrix.mul_assoc, ofEquiv_mul, mul_ofEquiv]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, secondTrace, cupCapPairing, Matrix.of_apply, Equiv.prodUnique_symm_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change k () (b, d) * (M (i, b) (m, x1) * c (x1, d) ()) = _
    ring
  · simp

namespace Obj

variable {L : Type} {F : Alphabet L}

/-- **The right curl of generated maps is a partial trace** of the crossing against the pairing
of the cup and the cap. -/
theorem read_rightTensorCurl {X D : Obj F} (c : 𝟙_ (Obj F) ⟶ X ⊗ D) (k : X ⊗ D ⟶ 𝟙_ (Obj F))
    (B : X ⊗ X ⟶ X ⊗ X) :
    read (rightTensorCurl c k B) =
      secondTrace (@id (Matrix (Word.Index F.dim X.word × Word.Index F.dim X.word)
          (Word.Index F.dim X.word × Word.Index F.dim X.word) ℂ) (read B) *
        ((1 : Matrix (Word.Index F.dim X.word) (Word.Index F.dim X.word) ℂ) ⊗ₖ
          cupCapPairing (J := Word.Index F.dim X.word) (D := Word.Index F.dim D.word) (read c) (read k))) := by
  refine Eq.trans ?_ (curl_matrix (I := Word.Index F.dim X.word) (D := Word.Index F.dim D.word)
    (read B) (read c) (read k))
  simp only [rightTensorCurl, read_comp, read_whiskerLeft, read_whiskerRight, read_associator_hom,
    read_associator_inv, read_rightUnitor_hom, read_rightUnitor_inv]
  rfl

end Obj

end SymPlGH.Decision.Spaces

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The right curl in an idempotent completion** is the right curl of the underlying maps. -/
theorem rightTensorCurl_f {X D : Karoubi C}
    (c : (letI := monoidal (C := C); 𝟙_ (Karoubi C) ⟶ X ⊗ D))
    (k : (letI := monoidal (C := C); X ⊗ D ⟶ 𝟙_ (Karoubi C)))
    (B : (letI := monoidal (C := C); X ⊗ X ⟶ X ⊗ X)) :
    letI := monoidal (C := C)
    (rightTensorCurl c k B).f = rightTensorCurl c.f k.f B.f := by
  let _ := monoidal (C := C)
  have hc : c.f ≫ (X.p ⊗ₘ D.p) = c.f := Karoubi.comp_p c
  have hk : (X.p ⊗ₘ D.p) ≫ k.f = k.f := Karoubi.p_comp k
  have hB : (X.p ⊗ₘ X.p) ≫ B.f = B.f := Karoubi.p_comp B
  have hB' : B.f ≫ (X.p ⊗ₘ X.p) = B.f := Karoubi.comp_p B
  simp only [rightTensorCurl, Karoubi.comp_f]
  change (X.p ≫ (ρ_ X.X).inv) ≫ (X.p ⊗ₘ c.f) ≫ ((X.p ⊗ₘ (X.p ⊗ₘ D.p)) ≫ (α_ X.X X.X D.X).inv) ≫
      (B.f ⊗ₘ D.p) ≫ (((X.p ⊗ₘ X.p) ⊗ₘ D.p) ≫ (α_ X.X X.X D.X).hom) ≫ (X.p ⊗ₘ k.f) ≫
      ((X.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X.X).hom) = _
  have e1 : (X.p ⊗ₘ c.f) ≫ (X.p ⊗ₘ (X.p ⊗ₘ D.p)) = X.X ◁ c.f ≫ X.p ▷ (X.X ⊗ D.X) := by
    rw [tensorHom_comp_tensorHom, X.idem, hc, tensorHom_def']
  have e2 : (B.f ⊗ₘ D.p) ≫ ((X.p ⊗ₘ X.p) ⊗ₘ D.p) = B.f ▷ D.X ≫ (X.X ⊗ X.X) ◁ D.p := by
    rw [tensorHom_comp_tensorHom, hB', D.idem, tensorHom_def]
  have e3 : (X.p ⊗ₘ k.f) ≫ (X.p ⊗ₘ 𝟙 (𝟙_ C)) = X.p ▷ (X.X ⊗ D.X) ≫ X.X ◁ k.f := by
    rw [tensorHom_comp_tensorHom, X.idem]
    erw [Category.comp_id]
    rw [tensorHom_def]
    rfl
  have hBl : (X.p ▷ X.X) ≫ B.f = B.f := by
    rw [← hB, ← Category.assoc, tensorHom_def, ← comp_whiskerRight_assoc, X.idem]
  have hBr : B.f ≫ (X.p ▷ X.X) = B.f := by
    rw [← hB', Category.assoc, tensorHom_def', Category.assoc, ← comp_whiskerRight, X.idem]
  have hkl : (X.X ◁ D.p) ≫ k.f = k.f := by
    rw [← hk, ← Category.assoc, tensorHom_def', ← whiskerLeft_comp_assoc, D.idem]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hBl,
    associator_naturality_right_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hkl,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hBr,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  erw [associator_inv_naturality_left_assoc]
  rw [← comp_whiskerRight_assoc, hBl]

end SymPlGH.IdempotentCompletion

namespace SymPlGH

open CategoryTheory MonoidalCategory

/-- The right curl in a monoidal full subcategory is the right curl of the underlying maps. -/
theorem fullSubcategory_rightTensorCurl_hom {C : Type*} [Category C] [MonoidalCategory C]
    (P : ObjectProperty C) [P.IsMonoidal] {X D : P.FullSubcategory}
    (c : 𝟙_ P.FullSubcategory ⟶ X ⊗ D) (k : X ⊗ D ⟶ 𝟙_ P.FullSubcategory) (B : X ⊗ X ⟶ X ⊗ X) :
    (rightTensorCurl c k B).hom = rightTensorCurl c.hom k.hom B.hom := rfl

end SymPlGH
