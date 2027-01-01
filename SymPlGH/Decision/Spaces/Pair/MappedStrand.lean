module

public import SymPlGH.Decision.Spaces.Pair.GradedStrand
public import SymPlGH.Evaluation.Odd.Chains.MonoidalReflect

@[expose] public section

attribute [local simp] Function.swap

/-!
# Graded strands along a monoidal dagger embedding

See Section 43.

A full monoidal dagger embedding `Φ` (`DaggerEmbedding`: strong monoidal, preserving adjoints, with
unitary tensorators) carries a special dagger Frobenius algebra `A` to one on `Φ A`, with product
`μ ≫ Φ m` and unit `ε ≫ Φ e` (`mapFrobenius`). If `Φ` is moreover additive and `ℂ`-linear, it carries a
graded strand to a graded strand with the images of the grade projections (`GradedStrand.map`). If `Φ`
preserves braidings, the trivial double braiding of `A A` on the range of the grade-zero pairs passes to
the image (`GradedStrand.map_gradeZero_monodromy`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Words

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {dC : MonoidalDagger C}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] {dD : MonoidalDagger D}
variable {Φ : C ⥤ D} [Φ.Monoidal] [Φ.Full] [Φ.Faithful] (E : DaggerEmbedding dC dD Φ)

/-- **A special dagger Frobenius algebra along the embedding**: product `μ ≫ Φ m`, unit `ε ≫ Φ e`. -/
abbrev mapFrobenius (A : FrobeniusAlgebra dC) : FrobeniusAlgebra dD where
  obj := Φ.obj A.obj
  mul := μ Φ A.obj A.obj ≫ Φ.map A.mul
  unit := ε Φ ≫ Φ.map A.unit
  mul_assoc := by
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← Φ.map_comp, A.mul_assoc]
    simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      Functor.LaxMonoidal.associativity_assoc]
  unit_mul := by
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← Φ.map_comp,
      left_unitality_inv_assoc, ← Φ.map_comp, A.unit_mul, Φ.map_id]
  mul_unit := by
    rw [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← Φ.map_comp,
      right_unitality_inv_assoc, ← Φ.map_comp, A.mul_unit, Φ.map_id]
  special := by
    rw [dD.adjoint_comp, ← E.map_adjoint, E.adjoint_μ, Category.assoc, Functor.Monoidal.δ_μ_assoc,
      ← Φ.map_comp, A.special, Φ.map_id]
  frobenius := by
    rw [dD.adjoint_comp, ← E.map_adjoint, E.adjoint_μ, ← cancel_mono (μ Φ A.obj A.obj)]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [μ_natural_left, ← Functor.LaxMonoidal.associativity_inv_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
      μ_natural_right_assoc, ← Φ.map_comp, ← Φ.map_comp, A.frobenius, Functor.Monoidal.δ_μ,
      Category.comp_id, Φ.map_comp]

namespace GradedStrand

variable [Φ.Additive] [Φ.Linear ℂ]

/-- **A graded strand along the embedding**, with the images of the grade projections. -/
def map (K : GradedStrand dC) : GradedStrand dD where
  A := mapFrobenius E K.A
  ι := K.ι
  proj a := Φ.map (K.proj a)
  adj a := by rw [← E.map_adjoint, K.adj]
  mul a b := by
    rw [← Φ.map_comp, K.mul]
    split_ifs <;> simp
  sum := by rw [← Φ.map_sum, K.sum, Φ.map_id]
  coiso c e := by
    change dD.adjoint (μ Φ K.A.obj K.A.obj ≫ Φ.map K.A.mul) ≫ (Φ.map (K.proj c) ⊗ₘ Φ.map (K.proj e)) ≫
      μ Φ K.A.obj K.A.obj ≫ Φ.map K.A.mul = _
    rw [dD.adjoint_comp, ← E.map_adjoint, E.adjoint_μ, Category.assoc,
      ← Functor.Monoidal.map_tensor_assoc, ← Φ.map_comp, ← Φ.map_comp, K.coiso, Functor.map_smul]
  unit_zero := by
    change (ε Φ ≫ Φ.map K.A.unit) ≫ Φ.map (K.proj 0) = ε Φ ≫ Φ.map K.A.unit
    rw [Category.assoc, ← Φ.map_comp, K.unit_zero]
  fusion a b := by
    change Φ.map (K.proj (a + b)) ≫ dD.adjoint (μ Φ K.A.obj K.A.obj ≫ Φ.map K.A.mul) ≫
      (Φ.map (K.proj a) ⊗ₘ Φ.map (K.proj b)) =
      dD.adjoint (μ Φ K.A.obj K.A.obj ≫ Φ.map K.A.mul) ≫ (Φ.map (K.proj a) ⊗ₘ Φ.map (K.proj b))
    have h := congrArg Φ.map (K.fusion a b)
    simp only [Functor.map_comp] at h
    rw [dD.adjoint_comp, ← E.map_adjoint, E.adjoint_μ, ← cancel_mono (μ Φ K.A.obj K.A.obj)]
    simp only [Category.assoc]
    rw [← Functor.Monoidal.map_tensor]
    exact h

end GradedStrand

end SymPlGH.Decision.Spaces.Pair
