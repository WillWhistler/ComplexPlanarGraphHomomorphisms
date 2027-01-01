module

public import SymPlGH.Literature.CompactOpeningOrthonormalSplit
public import SymPlGH.Literature.CompactOpeningMorphismCompletion

/-!
# Faithful states at the scalar-simple objects of a completed palette

Section 13 (the C⋆ completion). In the category with completed Hom spaces of a C⋆ norm an arrow
with zero adjoint square is zero, its norm squared being the norm of the square (`CStarNorm.completed_faithful`). At a
scalar-simple object whose adjoint squares are squares of endomorphisms, the adjoint squares are nonnegative
scalars (`adjointSquare_nonneg`), so the scalar of an endomorphism is a faithful state
(`CStarNorm.completedRowState`), the input of the orthonormal splitting.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CompactOpening

open CategoryTheory ComplexDagger

universe u v

section Positive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- **An adjoint square at a scalar-simple object is a nonnegative scalar** when it is the square of an
endomorphism. -/
theorem adjointSquare_nonneg {A : C} (h : ScalarSimple A)
    (sq : ∀ (Y : C) (g : A ⟶ Y), ∃ k : A ⟶ A, g ≫ d.adjoint g = k ≫ d.adjoint k)
    (Y : C) (g : A ⟶ Y) (c : ℂ) (hc : g ≫ d.adjoint g = c • 𝟙 A) : 0 ≤ c.re := by
  obtain ⟨k, hk⟩ := sq Y g
  obtain ⟨c', rfl⟩ := h.scalar k
  have e : c • 𝟙 A = (c' * star c') • 𝟙 A := by
    rw [← hc, hk, map_smulₛₗ, d.adjoint_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    rfl
  have hc' := smul_left_injective ℂ h.id_ne_zero e
  rw [hc', show c' * star c' = ((Complex.normSq c' : ℝ) : ℂ) from Complex.mul_conj c', Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end Positive

namespace CStarNorm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C} (N : CStarNorm d)

/-- **An arrow of the completed category with zero adjoint square is zero.** -/
theorem completed_faithful {X Y : N.Completed} (g : X ⟶ Y) (h : g ≫ N.dagger.adjoint g = 0) : g = 0 := by
  have e := N.completed_cstar (X := (show C from X)) (Y := (show C from Y)) g
  have e' : N.completedComp g (N.completedAdjoint g) = 0 := h
  rw [e', norm_zero] at e
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e.symm)

/-- **The faithful scalar state at a scalar-simple object of the completed category** whose adjoint squares are
squares of endomorphisms. -/
def completedRowState {A : N.Completed} (h : ScalarSimple A)
    (sq : ∀ (Y : N.Completed) (g : A ⟶ Y), ∃ k : A ⟶ A, g ≫ N.dagger.adjoint g = k ≫ N.dagger.adjoint k) :
    N.dagger.RowState A :=
  h.scalarRowState (adjointSquare_nonneg h sq) (fun _ g hg => completed_faithful N g hg)

end CStarNorm

end SymPlGH.CompactOpening
