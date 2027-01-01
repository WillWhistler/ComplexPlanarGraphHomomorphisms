module

public import SymPlGH.Tensor.Symmetry.Semisimple
public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Decomposition into scalar simples from generalized inverses

Lemma 13.33 in the form used for the idempotent completion of an opened category. In an idempotent
complete `ℂ`-linear category with finite-dimensional endomorphism spaces in which every arrow has a
generalized inverse (`f g f = f`), every object is a finite direct sum of scalar simples inside
itself. A non-scalar endomorphism `f` has an eigenvalue `λ` with an eigenvector `h ≠ 0` for
postcomposition, so `a = f - λ` is nonzero with `h a = 0`; for a generalized inverse `g` of `a` the
idempotent `a g` is neither `0` (it fixes `a`) nor `1` (it kills `h`). Splitting it and its
complement lowers the endomorphism dimension. No finite biproducts are used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory Limits SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- **A non-scalar endomorphism of a regular finite-dimensional endomorphism algebra yields a
nontrivial idempotent.** -/
theorem exists_idempotent_of_nonscalar {X : C} [FiniteDimensional ℂ (X ⟶ X)]
    (gi : ∀ f : X ⟶ X, ∃ g : X ⟶ X, f ≫ g ≫ f = f) (f : X ⟶ X) (hf : ∀ c : ℂ, f ≠ c • 𝟙 X) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ q ≠ 0 ∧ q ≠ 𝟙 X := by
  have live : 𝟙 X ≠ 0 := fun z => hf 0 (by
    rw [zero_smul, ← Category.comp_id f, z, Limits.comp_zero])
  have : Nontrivial (X ⟶ X) := ⟨⟨𝟙 X, 0, live⟩⟩
  let L : Module.End ℂ (X ⟶ X) :=
    { toFun := fun h => h ≫ f
      map_add' := fun h k => Preadditive.add_comp _ _ _ h k f
      map_smul' := fun c h => by simp only [Linear.smul_comp, RingHom.id_apply] }
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue L
  obtain ⟨h, hh⟩ := hμ.exists_hasEigenvector
  have eig : h ≫ f = μ • h := Module.End.mem_eigenspace_iff.mp hh.1
  let a : X ⟶ X := f - μ • 𝟙 X
  have ha : a ≠ 0 := fun z => hf μ (sub_eq_zero.mp z)
  have hka : h ≫ a = 0 := by
    simp only [a, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, eig, sub_self]
  obtain ⟨g, hg⟩ := gi a
  refine ⟨a ≫ g, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g, ← Category.assoc a, hg]
  · intro z
    apply ha
    rw [← hg, ← Category.assoc, z, Limits.zero_comp]
  · intro one
    apply hh.2
    rw [← Category.comp_id h, ← one, ← Category.assoc, hka, Limits.zero_comp]

/-- **Decomposition into scalar simples from generalized inverses**, without finite sums. -/
theorem exists_decomposition_of_regular [IsIdempotentComplete C]
    (fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A))
    (gi : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) (X : C) :
    ∃ n, Nonempty (FiniteDecomposition (simpleLabel C) X n) := by
  suffices H : ∀ N : ℕ, ∀ X : C, Module.finrank ℂ (X ⟶ X) ≤ N →
      ∃ n, Nonempty (FiniteDecomposition (simpleLabel C) X n) from H _ X le_rfl
  intro N
  induction N with
  | zero =>
    intro X hX
    have : Module.finrank ℂ (X ⟶ X) = 0 := Nat.le_zero.mp hX
    have := fin X
    have z : 𝟙 X = 0 := by
      have := Module.finrank_zero_iff.mp ‹Module.finrank ℂ (X ⟶ X) = 0›
      exact Subsingleton.elim _ _
    exact ⟨0, ⟨emptyDecomposition z⟩⟩
  | succ N ih =>
    intro X hX
    have := fin X
    by_cases zero : 𝟙 X = 0
    · exact ⟨0, ⟨emptyDecomposition zero⟩⟩
    by_cases scalar : ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X
    · have hs : ScalarSimple X := ⟨zero, scalar⟩
      exact ⟨1, ⟨singleDecomposition X hs⟩⟩
    push Not at scalar
    obtain ⟨f, hf⟩ := scalar
    obtain ⟨q, idem, q0, q1⟩ := exists_idempotent_of_nonscalar (fun f => gi f) f hf
    have cidem : (𝟙 X - q) ≫ (𝟙 X - q) = 𝟙 X - q := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, idem, sub_self, sub_zero]
    obtain ⟨Y₁, i₁, p₁, ip₁, pi₁⟩ := IsIdempotentComplete.idempotents_split X q idem
    obtain ⟨Y₂, i₂, p₂, ip₂, pi₂⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - q) cidem
    have lt₁ := finrank_range_lt i₁ p₁ ip₁ (by rw [pi₁]; exact q1)
    have lt₂ := finrank_range_lt i₂ p₂ ip₂ (by
      rw [pi₂]; intro e; apply q0
      have := congrArg (fun g => 𝟙 X - g) e
      simpa using this)
    obtain ⟨n₁, ⟨D₁⟩⟩ := ih Y₁ (Nat.lt_succ_iff.mp (lt_of_lt_of_le lt₁.2 hX))
    obtain ⟨n₂, ⟨D₂⟩⟩ := ih Y₂ (Nat.lt_succ_iff.mp (lt_of_lt_of_le lt₂.2 hX))
    have iq : i₁ ≫ q = i₁ := by rw [← pi₁, ← Category.assoc, ip₁, Category.id_comp]
    have iq' : i₂ ≫ q = 0 := by
      have e : i₂ ≫ (𝟙 X - q) = i₂ := by rw [← pi₂, ← Category.assoc, ip₂, Category.id_comp]
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_self] at e
      exact e
    have h₁₂ : i₁ ≫ p₂ = 0 := by
      calc i₁ ≫ p₂ = i₁ ≫ (p₂ ≫ i₂) ≫ p₂ := by rw [Category.assoc, ip₂, Category.comp_id]
        _ = 0 := by
          rw [pi₂, ← Category.assoc, Preadditive.comp_sub, Category.comp_id, iq, sub_self,
            Limits.zero_comp]
    have h₂₁ : i₂ ≫ p₁ = 0 := by
      calc i₂ ≫ p₁ = i₂ ≫ (p₁ ≫ i₁) ≫ p₁ := by rw [Category.assoc, ip₁, Category.comp_id]
        _ = 0 := by rw [pi₁, ← Category.assoc, iq', Limits.zero_comp]
    exact ⟨n₁ + n₂, FiniteDecomposition.ofSplit i₁ p₁ i₂ p₂ ip₁ ip₂ h₁₂ h₂₁
      (by rw [pi₁, pi₂, add_sub_cancel]) D₁ D₂⟩

/-- **Structural semisimplicity from generalized inverses**, without finite sums. -/
theorem semisimple_of_regular [IsIdempotentComplete C] (fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A))
    (gi : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) :
    SymPlGH.CompactOpening.StructuralGrading.Semisimple (C := C) :=
  fun X => exists_decomposition_of_regular fin gi X

end SymPlGH.Tensor.Symmetry
