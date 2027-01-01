module

public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Spectral projections in a positive dagger category

Theorem 13.32 and Section 13: the identity splits into minimal projections in its endomorphism algebra, and
each corresponding range has scalar endomorphisms, since a nonscalar self-adjoint matrix would split it
further by spectral projections.

Let `X` carry a faithful positive row state `τ` and have finite-dimensional endomorphisms.
Postcomposition by a self-adjoint `h : X ⟶ X` is a symmetric operator on the pre-Hilbert
space of the row (`RowState.right`), and `f ↦ right f` is injective. Its spectral theorem
gives orthogonal self-adjoint idempotents `E μ` in `X ⟶ X`, one for each eigenvalue,
with `∑ E μ = 𝟙`, `h = ∑ μ • E μ`, each commuting with every arrow commuting with `h`
(`exists_spectralProjections`). A non-scalar self-adjoint arrow therefore has a
self-adjoint idempotent different from `0` and `𝟙` (`exists_projection_of_nonscalar`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory Polynomial
open scoped InnerProductSpace

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

namespace RowStateSpectral

variable {X : C} (τ : d.RowState X)

/-- Postcomposition at the row of `X` itself. -/
abbrev R (f : X ⟶ X) : Module.End ℂ (τ.Vectors X) := τ.right f

/-- The representation is anti-multiplicative. -/
theorem r_comp (f g : X ⟶ X) : R τ (f ≫ g) = R τ g * R τ f := by
  apply LinearMap.ext; intro x
  obtain ⟨a, rfl⟩ := (τ.vector X).surjective x
  simp [Category.assoc]

/-- The representation sends identities to the identity. -/
theorem r_id : R τ (𝟙 X) = 1 := by
  apply LinearMap.ext; intro x
  obtain ⟨a, rfl⟩ := (τ.vector X).surjective x
  simp

/-- The representation is additive. -/
theorem r_add (f g : X ⟶ X) : R τ (f + g) = R τ f + R τ g := by
  apply LinearMap.ext; intro x
  obtain ⟨a, rfl⟩ := (τ.vector X).surjective x
  simp [Preadditive.comp_add]

/-- The representation is linear in scalars. -/
theorem r_smul (c : ℂ) (f : X ⟶ X) : R τ (c • f) = c • R τ f := by
  apply LinearMap.ext; intro x
  obtain ⟨a, rfl⟩ := (τ.vector X).surjective x
  simp [Linear.comp_smul]

/-- The representation is injective. -/
theorem r_injective : Function.Injective (R τ) := by
  intro f g h
  have := congrArg (fun T : Module.End ℂ (τ.Vectors X) => T (τ.vector X (𝟙 X))) h
  simpa using this

/-- Self-adjoint morphisms are represented by symmetric operators. -/
theorem r_symmetric {h : X ⟶ X} (sa : d.adjoint h = h) : (R τ h).IsSymmetric := by
  intro x y
  obtain ⟨a, rfl⟩ := (τ.vector X).surjective x
  obtain ⟨b, rfl⟩ := (τ.vector X).surjective y
  simp only [R, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.inner_vector,
    d.adjoint_comp, sa, Category.assoc]

/-- The image of postcomposition, as a subalgebra. -/
def image : Subalgebra ℂ (Module.End ℂ (τ.Vectors X)) where
  carrier := Set.range (R τ)
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨g ≫ f, r_comp τ g f⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, r_add τ f g⟩
  algebraMap_mem' c := ⟨c • 𝟙 X, by rw [r_smul, r_id]; rfl⟩

/-- Polynomials in a represented operator are represented. -/
theorem aeval_mem_image (h : X ⟶ X) (q : ℂ[X]) : aeval (R τ h) q ∈ image τ := by
  have hm : R τ h ∈ image τ := ⟨h, rfl⟩
  have e : aeval (R τ h) q = ((aeval (⟨R τ h, hm⟩ : image τ) q : image τ) :
      Module.End ℂ (τ.Vectors X)) :=
    aeval_algHom_apply (image τ).val (⟨R τ h, hm⟩ : image τ) q
  rw [e]
  exact SetLike.coe_mem _

/-- The arrow whose postcomposition is a given polynomial in `R h`. -/
def poly (h : X ⟶ X) (q : ℂ[X]) : X ⟶ X := (aeval_mem_image τ h q).choose

/-- The representation of a polynomial morphism is the polynomial of the representation. -/
theorem r_poly (h : X ⟶ X) (q : ℂ[X]) : R τ (poly τ h q) = aeval (R τ h) q :=
  (aeval_mem_image τ h q).choose_spec

end RowStateSpectral

open RowStateSpectral

/-- An element commuting with `b` commutes with every polynomial in `b`. -/
theorem commute_aeval {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (c : Commute a b)
    (q : ℂ[X]) : Commute a (aeval b q) := by
  induction q using Polynomial.induction_on with
  | C r => rw [aeval_C]; exact Algebra.commute_algebraMap_right r a
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih.mul_right c

variable {X : C}

/-- **Spectral projections** of a self-adjoint arrow at an object with a faithful row
state and finite-dimensional endomorphisms (Opening, introduction). -/
theorem exists_spectralProjections (τ : d.RowState X) [FiniteDimensional ℂ (X ⟶ X)]
    (h : X ⟶ X) (sa : d.adjoint h = h) :
    ∃ (Λ : Finset ℂ) (E : ℂ → (X ⟶ X)),
      (∀ μ ∈ Λ, E μ ≠ 0) ∧
      (∀ μ ∈ Λ, ∀ ν ∈ Λ, E μ ≫ E ν = if μ = ν then E μ else 0) ∧
      (∀ μ ∈ Λ, d.adjoint (E μ) = E μ) ∧
      (∑ μ ∈ Λ, E μ = 𝟙 X) ∧
      (h = ∑ μ ∈ Λ, μ • E μ) ∧
      (∀ μ, ∀ g : X ⟶ X, g ≫ h = h ≫ g → g ≫ E μ = E μ ≫ g) := by
  classical
  have : FiniteDimensional ℂ (τ.Vectors X) := inferInstanceAs (FiniteDimensional ℂ (X ⟶ X))
  set T := R τ h with hT
  have sym : T.IsSymmetric := r_symmetric τ sa
  set n := Module.finrank ℂ (τ.Vectors X)
  let b := sym.eigenvectorBasis (n := n) rfl
  let lam : Fin n → ℂ := fun i => (sym.eigenvalues (n := n) rfl i : ℂ)
  have eig : ∀ i, T.HasEigenvector (lam i) (b i) := fun i =>
    sym.hasEigenvector_eigenvectorBasis rfl i
  let Λ : Finset ℂ := Finset.univ.image lam
  have mem : ∀ i, lam i ∈ Λ := fun i => Finset.mem_image_of_mem lam (Finset.mem_univ i)
  let L : ℂ → ℂ[X] := fun μ => Lagrange.basis Λ id μ
  have evalL : ∀ μ ∈ Λ, ∀ i, (L μ).eval (lam i) = if lam i = μ then 1 else 0 := by
    intro μ hμ i
    by_cases e : lam i = μ
    · subst e; simpa using Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (mem i)
    · simpa [e] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm e) (mem i)
  -- polynomials in `T` are determined by their values on the eigenvalues
  have aeval_b : ∀ (q : ℂ[X]) i, aeval T q (b i) = q.eval (lam i) • b i := fun q i =>
    Module.End.aeval_apply_of_hasEigenvector (eig i)
  have ext_b : ∀ {A B : Module.End ℂ (τ.Vectors X)}, (∀ i, A (b i) = B (b i)) → A = B :=
    fun H => b.toBasis.ext H
  let E : ℂ → (X ⟶ X) := fun μ => poly τ h (L μ)
  have RE : ∀ μ, R τ (E μ) = aeval T (L μ) := fun μ => r_poly τ h (L μ)
  refine ⟨Λ, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ zero
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hμ
    have h0 := congrArg (fun A : Module.End ℂ (τ.Vectors X) => A (b i)) (RE (lam i))
    simp only [zero, aeval_b, evalL _ (mem i), ite_true, one_smul] at h0
    have : R τ (0 : X ⟶ X) = 0 := by simpa using r_smul τ 0 (0 : X ⟶ X)
    rw [this] at h0
    exact b.toBasis.ne_zero i (by simpa using h0.symm)
  · intro μ hμ ν hν
    apply r_injective τ
    rw [r_comp, RE, RE]
    split_ifs with e
    · subst e
      rw [RE]; apply ext_b; intro i
      rw [Module.End.mul_apply, aeval_b, map_smul, aeval_b, evalL _ hμ]
      split_ifs <;> simp
    · rw [show R τ (0 : X ⟶ X) = 0 by simpa using r_smul τ 0 (0 : X ⟶ X)]
      apply ext_b; intro i
      rw [Module.End.mul_apply, aeval_b, map_smul, aeval_b, evalL _ hμ, evalL _ hν]
      by_cases a : lam i = μ
      · simp [a, e]
      · simp [a]
  · intro μ hμ
    apply r_injective τ
    -- `R (adjoint f)` is the adjoint of `R f` as a sesquilinear statement
    have adjR : ∀ (f : X ⟶ X) (x y : τ.Vectors X),
        ⟪R τ (d.adjoint f) x, y⟫_ℂ = ⟪x, R τ f y⟫_ℂ := by
      intro f x y
      obtain ⟨a, rfl⟩ := (τ.vector X).surjective x
      obtain ⟨c, rfl⟩ := (τ.vector X).surjective y
      simp only [R, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.inner_vector,
        d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    have symE : (R τ (E μ)).IsSymmetric := by
      intro x y
      rw [RE]
      have key : ∀ i j, ⟪aeval T (L μ) (b i), b j⟫_ℂ = ⟪b i, aeval T (L μ) (b j)⟫_ℂ := by
        intro i j
        rw [aeval_b, aeval_b, evalL _ hμ, evalL _ hμ, inner_smul_left, inner_smul_right]
        by_cases hij : i = j
        · subst hij; split_ifs <;> simp
        · have o : ⟪b i, b j⟫_ℂ = 0 := b.orthonormal.2 hij
          simp [o]
      have hx := b.sum_repr x
      have hy := b.sum_repr y
      rw [← hx, ← hy]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, key]
    apply LinearMap.ext; intro x
    apply ext_inner_right ℂ; intro y
    rw [adjR, symE]
  · apply r_injective τ
    rw [r_id]
    have hsum : ∀ (s : Finset ℂ), R τ (∑ μ ∈ s, E μ) = ∑ μ ∈ s, R τ (E μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using r_smul τ 0 (0 : X ⟶ X)
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r_add, ih]
    rw [hsum]
    apply ext_b; intro i
    rw [LinearMap.sum_apply]
    simp only [RE, aeval_b]
    rw [Finset.sum_congr rfl (fun μ hμ => by rw [evalL μ hμ])]
    simp [mem i]
  · apply r_injective τ
    have hsum : ∀ (s : Finset ℂ), R τ (∑ μ ∈ s, μ • E μ) = ∑ μ ∈ s, μ • R τ (E μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using r_smul τ 0 (0 : X ⟶ X)
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r_add, ih, r_smul]
    rw [hsum, ← hT]
    apply ext_b; intro i
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, RE, aeval_b]
    rw [Finset.sum_congr rfl (fun μ hμ => by rw [evalL μ hμ])]
    simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, mem i,
      ite_true]
    exact (eig i).apply_eq_smul
  · intro μ g comm
    apply r_injective τ
    rw [r_comp, r_comp, RE]
    have c : Commute (R τ g) T := by
      rw [hT]; show R τ g * R τ h = R τ h * R τ g
      rw [← r_comp, ← r_comp, comm]
    exact ((commute_aeval c (L μ)).eq).symm

/-- A non-scalar self-adjoint arrow has a self-adjoint idempotent other than `0` and `𝟙`,
commuting with every arrow commuting with it. -/
theorem exists_projection_of_nonscalar (τ : d.RowState X) [FiniteDimensional ℂ (X ⟶ X)]
    (h : X ⟶ X) (sa : d.adjoint h = h) (nonscalar : ∀ c : ℂ, h ≠ c • 𝟙 X) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ d.adjoint q = q ∧ q ≠ 0 ∧ q ≠ 𝟙 X := by
  classical
  obtain ⟨Λ, E, live, orth, selfAdj, total, spec, -⟩ := exists_spectralProjections τ h sa
  have two : ∃ μ ∈ Λ, ∃ ν ∈ Λ, μ ≠ ν := by
    by_contra! all
    rcases Λ.eq_empty_or_nonempty with e | ⟨μ, hμ⟩
    · apply nonscalar 0
      rw [spec, e]; simp
    · apply nonscalar μ
      have single : Λ = {μ} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hμ, fun ν hν => all ν hν μ hμ⟩
      rw [single, Finset.sum_singleton] at total
      rw [spec, single, Finset.sum_singleton, total]
  obtain ⟨μ, hμ, ν, hν, ne⟩ := two
  refine ⟨E μ, by simpa using orth μ hμ μ hμ, selfAdj μ hμ, live μ hμ, fun one => live ν hν ?_⟩
  have := orth μ hμ ν hν
  simp only [ne, ite_false, one, Category.id_comp] at this
  exact this

/-- A non-scalar arrow has a non-scalar self-adjoint combination of itself and its adjoint. -/
theorem exists_selfAdjoint_nonscalar (f : X ⟶ X) (nonscalar : ∀ c : ℂ, f ≠ c • 𝟙 X) :
    ∃ h : X ⟶ X, d.adjoint h = h ∧ ∀ c : ℂ, h ≠ c • 𝟙 X := by
  let a : X ⟶ X := f + d.adjoint f
  let b : X ⟶ X := Complex.I • (d.adjoint f - f)
  have sa : d.adjoint a = a := by
    change d.adjoint (f + d.adjoint f) = f + d.adjoint f
    rw [map_add, d.adjoint_adjoint, add_comm]
  have sb : d.adjoint b = b := by
    change d.adjoint (Complex.I • (d.adjoint f - f)) = Complex.I • (d.adjoint f - f)
    rw [map_smulₛₗ, map_sub, d.adjoint_adjoint, starRingEnd_apply, Complex.star_def,
      Complex.conj_I, neg_smul, smul_sub, smul_sub, neg_sub]
  by_cases ha : ∀ c : ℂ, a ≠ c • 𝟙 X
  · exact ⟨a, sa, ha⟩
  by_cases hb : ∀ c : ℂ, b ≠ c • 𝟙 X
  · exact ⟨b, sb, hb⟩
  push Not at ha hb
  obtain ⟨α, hα⟩ := ha
  obtain ⟨β, hβ⟩ := hb
  exfalso
  apply nonscalar ((α - Complex.I⁻¹ * β) / 2)
  have e : (2 : ℂ) • f = a - Complex.I⁻¹ • b := by
    simp only [a, b, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
    rw [two_smul]; abel
  have e2 : (2 : ℂ) • f = (α - Complex.I⁻¹ * β) • 𝟙 X := by
    rw [e, hα, hβ, smul_smul, ← sub_smul]
  have : f = (1 / 2 : ℂ) • ((2 : ℂ) • f) := by
    rw [smul_smul]; norm_num
  rw [this, e2, smul_smul]
  congr 1
  ring

end SymPlGH.Tensor.Symmetry
