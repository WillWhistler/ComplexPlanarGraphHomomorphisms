module

public import SymPlGH.Evaluation.Symmetric.Extension
public import SymPlGH.Tensor.Opening.NullIdeal
public import SymPlGH.Core.Matrix.MatrixUnitaries

/-!
# The trace of an arrow of the ranges as a closed sandwich

See Lemma 17.16 and Section 17 (the faithful expectation). In the
ranges of an alphabet with letter duals the closed value of an arrow `a : X → X` between the cup of
the word of `X`, cut down by the idempotent of `X`, and its adjoint is the trace of `a`
(`extRange_sand_trace`): the cup of a word is the standard pairing of its coordinates
(`coevM_sandwich`). So a nonzero arrow `u` has the nonzero closed value `Tr (u u*)` against that
context (`extRange_sand_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- A permutation matrix is unitary: `P* P = 1`. -/
theorem ofEquiv_adj_mul_self {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (ofEquiv e)ᴴ * ofEquiv e = 1 :=
  ofEquiv_adj_mul e

/-- A permutation matrix is unitary: `P P* = 1`. -/
theorem ofEquiv_mul_adj_self {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    ofEquiv e * (ofEquiv e)ᴴ = 1 :=
  mul_ofEquiv_adj e

/-- **The cup of a pairing sandwiches a matrix to its trace.** -/
theorem coevM_sandwich {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (σ : I ≃ J)
    (A : Matrix I I ℂ) :
    (coevM σ)ᴴ * (A ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ = Matrix.of fun _ _ => A.trace := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    coevM, Matrix.of_apply, Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (σ i)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single (σ i)] <;> simp (config := { contextual := true })
    · intro j _ hj
      rw [Finset.sum_eq_single (σ j)]
      · simp [σ.injective.ne hj]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The sandwich of a matrix between the unit, a cup cut down by a self-adjoint idempotent, and its
adjoint is its trace. -/
theorem cup_sandwich_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (σ : I ≃ J)
    (Λ : Matrix (Unit × Unit) Unit ℂ) (hΛ : Λᴴ * Λ = 1) (P A : Matrix I I ℂ) (hP : Pᴴ = P) (hA : A = P * A * P) :
    (((1 : Matrix Unit Unit ℂ) ⊗ₖ ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)) * Λ)ᴴ *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix J J ℂ))) *
        (((1 : Matrix Unit Unit ℂ) ⊗ₖ ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)) * Λ) =
      A.trace • (1 : Matrix Unit Unit ℂ) := by
  have inner : ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)ᴴ * (A ⊗ₖ (1 : Matrix J J ℂ)) *
      ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ) = A.trace • (1 : Matrix Unit Unit ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP]
    calc (coevM σ)ᴴ * (P ⊗ₖ (1 : Matrix J J ℂ)) * (A ⊗ₖ (1 : Matrix J J ℂ)) * ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)
        = (coevM σ)ᴴ * ((P ⊗ₖ (1 : Matrix J J ℂ)) * (A ⊗ₖ (1 : Matrix J J ℂ)) * (P ⊗ₖ (1 : Matrix J J ℂ))) *
            coevM σ := by simp only [Matrix.mul_assoc]
      _ = (coevM σ)ᴴ * ((P * A * P) ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      _ = A.trace • (1 : Matrix Unit Unit ℂ) := by
          rw [← hA, coevM_sandwich]
          ext u v
          cases u; cases v
          simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  calc Λᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)ᴴ) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix J J ℂ))) *
        (((1 : Matrix Unit Unit ℂ) ⊗ₖ ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)) * Λ)
      = Λᴴ * (((1 : Matrix Unit Unit ℂ) ⊗ₖ ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)ᴴ) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix J J ℂ))) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ))) * Λ := by
        simp only [Matrix.mul_assoc]
    _ = Λᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ (((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ)ᴴ * (A ⊗ₖ (1 : Matrix J J ℂ)) *
          ((P ⊗ₖ (1 : Matrix J J ℂ)) * coevM σ))) * Λ := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    _ = A.trace • (1 : Matrix Unit Unit ℂ) := by
        rw [inner, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hΛ]

section Ranges

variable (F₂ : Alphabet Unit) (D₂ : LetterDuals F₂)

/-- The range of the dual word of a range, with the identity idempotent. -/
def dualWordRange (X : ExtRanges F₂) : ExtRanges F₂ :=
  ⟨(toKaroubi (Obj F₂)).obj ⟨D₂.word X.obj.X.word⟩, (Obj.complexDagger F₂).adjoint_id _⟩

/-- The cup of a word: the standard pairing of its coordinates with those of its dual word. -/
def wordCup (X : Obj F₂) : 𝟙_ (Obj F₂) ⟶ X ⊗ ⟨D₂.word X.word⟩ :=
  Obj.ofMem (coevM (D₂.equiv X.word)) (D₂.coev_mem' X.word)

/-- The cup of the word of a range, cut down by its idempotent. -/
def rangeCupF (X : ExtRanges F₂) : 𝟙_ (Obj F₂) ⟶ X.obj.X ⊗ ⟨D₂.word X.obj.X.word⟩ :=
  wordCup F₂ D₂ X.obj.X ≫ (X.obj.p ▷ _)

/-- The cup of a range is fixed by the projection. -/
theorem rangeCupF_idem (X : ExtRanges F₂) :
    rangeCupF F₂ D₂ X ≫ (X.obj.p ▷ (⟨D₂.word X.obj.X.word⟩ : Obj F₂)) = rangeCupF F₂ D₂ X := by
  rw [rangeCupF, Category.assoc, ← comp_whiskerRight, X.obj.idem]

/-- The range projection on the cup leg of the trace context is absorbed by the range cup. -/
theorem traceCtx_corner (X : ExtRanges F₂) :
    𝟙 (𝟙_ (Obj F₂)) ≫ ((λ_ (𝟙_ (Obj F₂))).inv ≫ (𝟙_ (Obj F₂) ◁ rangeCupF F₂ D₂ X)) ≫
        (𝟙 (𝟙_ (Obj F₂)) ⊗ₘ (X.obj.p ⊗ₘ 𝟙 (⟨D₂.word X.obj.X.word⟩ : Obj F₂))) =
      (λ_ (𝟙_ (Obj F₂))).inv ≫ (𝟙_ (Obj F₂) ◁ rangeCupF F₂ D₂ X) := by
  rw [Category.id_comp, Category.assoc, id_tensorHom, tensorHom_id, ← whiskerLeft_comp, rangeCupF_idem]

/-- **The trace context of a range**: the unit, the cup of its word cut down by its idempotent. -/
def traceCtx (X : ExtRanges F₂) : 𝟙_ (ExtRanges F₂) ⟶ 𝟙_ (ExtRanges F₂) ⊗ (X ⊗ dualWordRange F₂ D₂ X) :=
  ObjectProperty.homMk ⟨(λ_ (𝟙_ (Obj F₂))).inv ≫ (𝟙_ (Obj F₂) ◁ rangeCupF F₂ D₂ X), traceCtx_corner F₂ D₂ X⟩

/-- The closed sandwich of an arrow of the ranges with the trace context is the trace of its
    reading times the identity. -/
theorem extRange_sand_trace (X : ExtRanges F₂) (a : X ⟶ X) :
    Tensor.Opening.sand (extRangeDagger F₂) (𝟙_ (ExtRanges F₂)) (dualWordRange F₂ D₂ X) (traceCtx F₂ D₂ X) a =
      (Obj.read (DaggerKaroubi.underlying _ a)).trace • 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  apply Obj.read_injective
  simp only [Tensor.Opening.sand, Tensor.Opening.ctx, DaggerKaroubi.underlying]
  change (Obj.read ((λ_ (𝟙_ (Obj F₂))).inv ≫ (𝟙_ (Obj F₂) ◁ rangeCupF F₂ D₂ X)))ᴴ *
      Obj.read (𝟙 (𝟙_ (Obj F₂)) ⊗ₘ (a.hom.f ⊗ₘ 𝟙 (⟨D₂.word X.obj.X.word⟩ : Obj F₂))) *
      Obj.read ((λ_ (𝟙_ (Obj F₂))).inv ≫ (𝟙_ (Obj F₂) ◁ rangeCupF F₂ D₂ X)) =
    Matrix.trace (Obj.read a.hom.f) • (1 : Matrix Unit Unit ℂ)
  rw [Obj.read_comp, Obj.read_whiskerLeft, rangeCupF, Obj.read_comp, Obj.read_whiskerRight,
    Obj.read_tensorHom, Obj.read_tensorHom, Obj.read_id, Obj.read_id]
  refine cup_sandwich_trace _ _ ?_ _ _ ?_ ?_
  · rw [Obj.read_leftUnitor_inv]
    exact ofEquiv_adj_mul_self _
  · exact congrArg Obj.read X.property
  · exact (congrArg Obj.read a.hom.comm).symm.trans (by rw [Obj.read_comp, Obj.read_comp, Matrix.mul_assoc])

end Ranges

end SymPlGH.Evaluation.Symmetric
