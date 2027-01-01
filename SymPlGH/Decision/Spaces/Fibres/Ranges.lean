module

public import SymPlGH.Tensor.Symmetry.Spectral
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Literature.CompactOpeningSquareBounds
public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Core.ConcreteMatrixCategorySemisimple

/-!
# Self-adjoint ranges of a positive finite category

Sections 13 and 17, used for Lemma 43.1 (sums and ranges are included). For a `ℂ`-linear dagger category `T` with
finite-dimensional Hom spaces and a faithful positive functional on every
endomorphism algebra (`RowState`), its self-adjoint ranges `DaggerKaroubi T`
inherit:

* a faithful positive functional on every endomorphism algebra, the restriction
  of the functional of the underlying object (`rangeRowState`), and
  finite-dimensional Hom spaces (`range_finiteDimensional`);
* a sum-of-squares bound for every arrow (`range_squareBound`): in the
  finite-dimensional algebra `End X`, the self-adjoint arrow `f f*` is
  `∑ μ E_μ` over real eigenvalues with self-adjoint idempotents `E_μ`, so
  `r 1 - f f* = ∑ (r - μ) E_μ E_μ*` is a sum of adjoint squares for `r ≥ ∑ |μ|`
  (`squareBound_of_rowState`);
* a scalar-simple unit when `T` has one (`range_unit_scalarSimple`);
* a unitary symmetry when `T` has one (`range_braiding_unitary`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v

section Bound

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- The eigenvalues of a self-adjoint arrow are real. -/
theorem eigenvalue_real {X : C} {Λ : Finset ℂ} {E : ℂ → (X ⟶ X)} {h : X ⟶ X}
    (sa : d.adjoint h = h) (live : ∀ μ ∈ Λ, E μ ≠ 0)
    (orth : ∀ μ ∈ Λ, ∀ ν ∈ Λ, E μ ≫ E ν = if μ = ν then E μ else 0)
    (selfAdj : ∀ μ ∈ Λ, d.adjoint (E μ) = E μ) (spec : h = ∑ μ ∈ Λ, μ • E μ) :
    ∀ ν ∈ Λ, (ν.re : ℂ) = ν := by
  classical
  intro ν hν
  have hadj : h = ∑ μ ∈ Λ, (starRingEnd ℂ μ) • E μ := by
    conv_lhs => rw [← sa, spec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_smulₛₗ, selfAdj μ hμ]
  have comp : ∀ c : ℂ → ℂ, (∑ μ ∈ Λ, c μ • E μ) ≫ E ν = c ν • E ν := by
    intro c
    rw [Preadditive.sum_comp]
    rw [Finset.sum_eq_single ν]
    · rw [Linear.smul_comp, orth ν hν ν hν]; simp
    · intro μ hμ ne
      rw [Linear.smul_comp, orth μ hμ ν hν]; simp [ne]
    · intro h; exact absurd hν h
  have e1 := comp id
  have e2 := comp (starRingEnd ℂ)
  simp only [id] at e1
  rw [← spec] at e1
  rw [← hadj, e1] at e2
  have e3 : (ν - starRingEnd ℂ ν) • E ν = 0 := by
    rw [sub_smul, e2, sub_self]
  rcases smul_eq_zero.mp e3 with z | z
  · have := Complex.conj_eq_iff_re.mp (sub_eq_zero.mp z).symm
    exact this
  · exact absurd z (live ν hν)

/-- **Sum-of-squares bound** for every arrow out of an object with a faithful
positive functional and finite-dimensional endomorphisms. -/
theorem squareBound_of_rowState {X Y : C} (τ : d.RowState X) [FiniteDimensional ℂ (X ⟶ X)]
    (f : X ⟶ Y) : ∃ r : ℝ, d.SquareBound f r := by
  classical
  have sa : d.adjoint (f ≫ d.adjoint f) = f ≫ d.adjoint f := by
    rw [d.adjoint_comp, d.adjoint_adjoint]
  obtain ⟨Λ, E, live, orth, selfAdj, total, spec, -⟩ :=
    Tensor.Symmetry.exists_spectralProjections τ _ sa
  have real := eigenvalue_real sa live orth selfAdj spec
  let r : ℝ := ∑ μ ∈ Λ, ‖μ‖
  have hr : 0 ≤ r := Finset.sum_nonneg fun μ _ => norm_nonneg μ
  refine ⟨r, hr, ?_⟩
  have le : ∀ μ ∈ Λ, μ.re ≤ r := fun μ hμ =>
    (Complex.re_le_norm μ).trans (Finset.single_le_sum (f := fun μ => ‖μ‖)
      (fun _ _ => norm_nonneg _) hμ)
  have e : (r : ℂ) • 𝟙 X - f ≫ d.adjoint f =
      ∑ μ ∈ Λ, (((r - μ.re : ℝ)) : ℂ) • (E μ ≫ d.adjoint (E μ)) := by
    rw [spec, ← total, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [selfAdj μ hμ, orth μ hμ μ hμ]; simp only [↓reduceIte]; rw [Complex.ofReal_sub, sub_smul, real μ hμ]
  rw [e]
  exact AddSubmonoid.sum_mem _ fun μ hμ =>
    d.smul_mem_squares (sub_nonneg.mpr (le μ hμ)) (d.square_mem (E μ))

end Bound

section Ranges

variable {T : Type u} [Category.{v} T] [Preadditive T] [Linear ℂ T]

attribute [local instance] karoubiLinear

variable (d : ComplexDagger T)

/-- The underlying arrow of a range arrow, as a linear map. -/
def underlyingLinear (P Q : DaggerKaroubi d) : (P ⟶ Q) →ₗ[ℂ] (P.obj.X ⟶ Q.obj.X) where
  toFun f := DaggerKaroubi.underlying d f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When the hom spaces of the ambient category are finite-dimensional, so are those of its target
    ranges. -/
theorem range_finiteDimensional (fin : ∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y))
    (P Q : DaggerKaroubi d) : FiniteDimensional ℂ (P ⟶ Q) :=
  haveI := fin P.obj.X Q.obj.X
  FiniteDimensional.of_injective (underlyingLinear d P Q) (DaggerKaroubi.underlying_injective d)

variable {d}

/-- **The functional of a range**: the functional of the underlying object
restricted to the corner. -/
def rangeRowState (P : DaggerKaroubi d) (τ : d.RowState P.obj.X) :
    (DaggerKaroubi.dagger d).RowState P where
  functional := τ.functional ∘ₗ underlyingLinear d P P
  hermitian a := τ.hermitian (DaggerKaroubi.underlying d a)
  positive Q f := τ.positive Q.obj.X (DaggerKaroubi.underlying d f)
  faithful Q f hf := DaggerKaroubi.underlying_injective d (by
    rw [τ.faithful Q.obj.X (DaggerKaroubi.underlying d f) hf]; rfl)

/-- **Square bounds on the ranges** (the source bounds of Lemma 13.33). -/
theorem range_squareBound (rows : ∀ X : T, d.RowState X)
    (fin : ∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y)) {P Q : DaggerKaroubi d} (f : P ⟶ Q) :
    ∃ r : ℝ, (DaggerKaroubi.dagger d).SquareBound f r :=
  haveI := range_finiteDimensional d fin P P
  squareBound_of_rowState (rangeRowState P (rows P.obj.X)) f

end Ranges

section Monoidal

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear ℂ T]
  [MonoidalPreadditive T] [MonoidalLinear ℂ T]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable (D : MonoidalDagger T)

omit [MonoidalPreadditive T] [MonoidalLinear ℂ T] in
/-- **The unit of the ranges is scalar-simple** when the unit of `T` is. -/
theorem range_unit_scalarSimple (h : ScalarSimple (𝟙_ T)) :
    ScalarSimple (𝟙_ (DaggerKaroubi D.toComplexDagger)) where
  id_ne_zero e := h.id_ne_zero (by
    have := congrArg (DaggerKaroubi.underlying D.toComplexDagger) e
    exact this)
  scalar f := by
    obtain ⟨c, hc⟩ := h.scalar (DaggerKaroubi.underlying D.toComplexDagger f)
    refine ⟨c, DaggerKaroubi.underlying_injective _ ?_⟩
    exact hc

variable [SymmetricCategory T]

attribute [local instance] IdempotentCompletion.symmetric

omit [MonoidalPreadditive T] [MonoidalLinear ℂ T] in
/-- **The symmetry of the ranges is unitary** when that of `T` is. -/
theorem range_braiding_unitary (unitary : ∀ X Y : T, D.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (P Q : DaggerKaroubi D.toComplexDagger) :
    (DaggerKaroubi.monoidalDagger D).adjoint (β_ P Q).hom = (β_ P Q).inv := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint ((P.obj.p ⊗ₘ Q.obj.p) ≫ (β_ P.obj.X Q.obj.X).hom) =
    (Q.obj.p ⊗ₘ P.obj.p) ≫ (β_ P.obj.X Q.obj.X).inv
  have hp : D.adjoint P.obj.p = P.obj.p := P.property
  have hq : D.adjoint Q.obj.p = Q.obj.p := Q.property
  rw [D.adjoint_comp, unitary, DaggerKaroubi.adjoint_tensor, hp, hq]
  exact (BraidedCategory.braiding_inv_naturality Q.obj.p P.obj.p).symm

end Monoidal

end SymPlGH.Decision.Spaces.Fibres
