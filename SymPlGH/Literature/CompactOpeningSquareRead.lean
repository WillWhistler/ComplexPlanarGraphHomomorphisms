module

public import SymPlGH.Literature.CompactOpeningContraction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Data.Fintype.Order
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Diagonal square read for the compact opening

The normalized caps and paired fibre bases are the coordinates of the
trivial coefficient of a square. For a finite basis expansion and its
bent adjoints, the coefficient is a sum of squares. Evaluation by a
faithful positive source functional detects every nonzero expansion.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {J : Type uJ} {γ : J → S} {i : J} {X Y : C}

/-- Bases with dual vectors for a normalized unit contraction. -/
structure NormalizedDualBasis (F : S ⥤ ModuleCat.{0} ℂ) [F.Monoidal] (γ : J → S) where
  dim : J → ℕ
  basis : ∀ k, Module.Basis (Fin (dim k)) ℂ (F.obj (γ k))
  dual : J → S
  pairing : ∀ k, ExactPairing (dual k) (γ k)
  cap : ∀ k, dual k ⊗ γ k ⟶ 𝟙_ S
  cap_cup : ∀ k, (pairing k).coevaluation ≫ cap k = 𝟙 _
  dualVector : ∀ k, Fin (dim k) → F.obj (dual k)
  contract : ∀ k (p q : Fin (dim k)),
    fibreCap (cap k) (dualVector k q) (basis k p) = if p = q then (dim k : ℂ)⁻¹ else 0

variable (B : NormalizedDualBasis F γ)

/-- Positions of a sector basis: a sector and a basis index. -/
abbrev BasisPosition := Σ k : J, Fin (B.dim k)

/-- A coefficient for every basis position. -/
abbrev BasisCoefficients (I : S ⥤ C) (X Y : C) :=
  ∀ p : BasisPosition B, I.obj (γ p.1) ⊗ X ⟶ Y

/-- The element of the opening summing the coefficients against the basis vectors over a set of
    positions. -/
noncomputable def basisSum (T : Finset (BasisPosition B)) (s : BasisCoefficients B I X Y) : Hom I F X Y :=
  ∑ p ∈ T, of (γ p.1) (s p) (B.basis p.1 p.2)

/-- The element of the opening summing the coefficients against the dual basis vectors over a set
    of positions. -/
noncomputable def dualBasisSum (T : Finset (BasisPosition B))
    (t : ∀ p : BasisPosition B, I.obj (B.dual p.1) ⊗ Y ⟶ X) : Hom I F Y X :=
  ∑ p ∈ T, of (B.dual p.1) (t p) (B.dualVector p.1 p.2)

private theorem expect_basis_pair (D : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (s : BasisCoefficients B I X Y) (t : ∀ p : BasisPosition B, I.obj (B.dual p.1) ⊗ Y ⟶ X)
    (p q : BasisPosition B) :
    expect D hUnit (comp (of (γ p.1) (s p) (B.basis p.1 p.2))
        (of (B.dual q.1) (t q) (B.dualVector q.1 q.2))) =
      if p = q then (B.dim p.1 : ℂ)⁻¹ • (bentCoefficient (B.pairing p.1).coevaluation (s p) ≫ t p) else 0 := by
  rcases p with ⟨k, p⟩
  rcases q with ⟨l, q⟩
  let := B.pairing l
  by_cases hkl : k = l
  · subst k
    rw [expect_comp_dual D hUnit (B.dual l) (B.cap l) (B.cap_cup l), B.contract]
    by_cases hpq : p = q
    · subst p
      simp
    · have hne : (⟨l, p⟩ : BasisPosition B) ≠ ⟨l, q⟩ := fun h => hpq (Sigma.mk.inj_iff.mp h).2.eq
      simp [hpq, hne]
  · have hne : (⟨k, p⟩ : BasisPosition B) ≠ ⟨l, q⟩ := fun h => hkl (congrArg Sigma.fst h)
    rw [expect_comp_dual_offdiag D hUnit (Ne.symm hkl) (B.dual l), ite_eq_right hne]

/-- The diagonal square read on a finite expansion in the supplied normalized basis. -/
theorem expect_basisSum_comp (D : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (T : Finset (BasisPosition B)) (s : BasisCoefficients B I X Y)
    (t : ∀ p : BasisPosition B, I.obj (B.dual p.1) ⊗ Y ⟶ X) :
    expect D hUnit (comp (basisSum B T s) (dualBasisSum B T t)) =
    ∑ p ∈ T, (B.dim p.1 : ℂ)⁻¹ • (bentCoefficient (B.pairing p.1).coevaluation (s p) ≫ t p) := by
  simp only [basisSum, dualBasisSum, map_sum, LinearMap.sum_apply, expect_basis_pair, Finset.sum_ite_eq']
  exact Finset.sum_congr rfl fun _ hp => by simp [hp]

/-- A faithful positive source functional detects every nonzero expansion
in the orthogonal square read. The adjoint and the faithful functional
here are the ones on the source category. -/
theorem expect_basisSum_square_pos (D : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (T : Finset (BasisPosition B)) (s : BasisCoefficients B I X Y)
    (adjoint : ∀ Z : C, (X ⟶ Z) → (Z ⟶ X))
    (τ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (nonneg : ∀ (Z : C) (a : X ⟶ Z), 0 ≤ (τ (a ≫ adjoint Z a)).re)
    (strict : ∀ (Z : C) (a : X ⟶ Z), a ≠ 0 → 0 < (τ (a ≫ adjoint Z a)).re)
    (bendInjective : ∀ k, Function.Injective (bentCoefficient (I := I) (X := X) (Y := Y) (B.pairing k).coevaluation))
    (hne : basisSum B T s ≠ 0) :
    0 < (τ (expect D hUnit (comp (basisSum B T s) (dualBasisSum B T (fun p =>
      adjoint _ (bentCoefficient (B.pairing p.1).coevaluation (s p))))))).re := by
  rw [expect_basisSum_comp]
  simp only [map_sum, Complex.re_sum, map_smul, smul_eq_mul]
  have term_eq (p : BasisPosition B) (z : ℂ) : (((B.dim p.1 : ℂ)⁻¹) * z).re =
      (B.dim p.1 : ℝ)⁻¹ * z.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [term_eq]
  refine Finset.sum_pos' (fun p _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (nonneg _ _)) ?_
  have hp : ∃ p ∈ T, s p ≠ 0 := by
    by_contra! h
    apply hne
    unfold basisSum
    apply Finset.sum_eq_zero
    intro p hp
    rw [h p hp, of_zero_left]
  obtain ⟨p, hpT, hp⟩ := hp
  have hdim : 0 < (B.dim p.1 : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt p.2.isLt)
  refine ⟨p, hpT, mul_pos (inv_pos.mpr hdim) (strict _ _ ?_)⟩
  intro hz
  apply hp
  apply bendInjective p.1
  simpa [bentCoefficient] using hz

end SymPlGH.CompactOpening
