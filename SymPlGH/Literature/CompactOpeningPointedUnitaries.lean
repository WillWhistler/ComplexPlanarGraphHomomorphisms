module

public import SymPlGH.Literature.CompactOpeningPointedCorners
public import Mathlib.Analysis.Real.Sqrt

/-!
# Unitary maps of point cuts

A positive scalar adjoint square normalizes a nonzero corner arrow to
a unitary. Ambient unitary coherence maps restrict to unitary maps of
the cuts they intertwine.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

namespace IdempotentCornerIso

variable {X Y : C} {p : X ⟶ X} {q : Y ⟶ Y}

/-- The inverse of a corner isomorphism is its adjoint. -/
def IsUnitary (i : IdempotentCornerIso p q) (d : ComplexDagger C) : Prop :=
  d.adjoint i.hom = i.inv

omit [MonoidalCategory C] in
/-- A corner isomorphism whose adjoint square is its source
projection is unitary. -/
theorem isUnitary_of_adjoint_square (d : ComplexDagger C) (i : IdempotentCornerIso p q)
    (pp : p ≫ p = p) (qq : q ≫ q = q) (dq : d.adjoint q = q)
    (square : i.hom ≫ d.adjoint i.hom = p) : i.IsUnitary d := by
  have invRight : i.inv ≫ p = i.inv := by
    calc
      i.inv ≫ p = (q ≫ i.inv ≫ p) ≫ p := congrArg (fun a => a ≫ p) i.inv_corner.symm
      _ = i.inv := by rw [Category.assoc q (i.inv ≫ p), Category.assoc i.inv p, pp, i.inv_corner]
  have homRight : i.hom ≫ q = i.hom := by
    calc
      i.hom ≫ q = (p ≫ i.hom ≫ q) ≫ q := congrArg (fun a => a ≫ q) i.hom_corner.symm
      _ = i.hom := by rw [Category.assoc p (i.hom ≫ q), Category.assoc i.hom q, qq, i.hom_corner]
  have adjointLeft : q ≫ d.adjoint i.hom = d.adjoint i.hom := by
    simpa only [d.adjoint_comp, dq] using congrArg d.adjoint homRight
  calc
    d.adjoint i.hom = q ≫ d.adjoint i.hom := adjointLeft.symm
    _ = (i.inv ≫ i.hom) ≫ d.adjoint i.hom := by rw [i.inv_hom_id]
    _ = i.inv ≫ p := by rw [Category.assoc, square]
    _ = i.inv := invRight

end IdempotentCornerIso

namespace UnitPointChart

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type*} (chart : UnitPointChart (C := C) P)

/-- A nonzero supported arrow with a nonnegative real adjoint-square
scalar normalizes to a unitary isomorphism of the two cuts. -/
theorem cut_nonzero_arrow_unitary
    (D : MonoidalDagger C)
    (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x))
    {X Y : C} (hX : TensorInverse X) (hY : TensorInverse Y) (x y : P) (f : X ⟶ Y)
    (support : chart.cut X x ≫ f ≫ chart.cut Y y = f) (nonzero : f ≠ 0)
    (nondegenerate : f ≫ D.adjoint f = 0 → f = 0)
    (nonnegative : ∃ r : ℝ, 0 ≤ r ∧ f ≫ D.adjoint f = (r : ℂ) • chart.cut X x) :
    ∃ r : ℝ, 0 < r ∧ f ≫ D.adjoint f = (r : ℂ) • chart.cut X x ∧
      ∃ i : IdempotentCornerIso (chart.cut X x) (chart.cut Y y),
        i.IsUnitary D.toComplexDagger ∧ i.hom = (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • f := by
  obtain ⟨r, hr, square⟩ := nonnegative
  have rLive : r ≠ 0 := by
    intro zero
    exact nonzero (nondegenerate (by simpa only [zero, Complex.ofReal_zero, zero_smul] using square))
  have rPositive : 0 < r := lt_of_le_of_ne hr (Ne.symm rLive)
  let s : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have sLive : s ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos_of_pos rPositive)))
  have starS : star s = s := by
    dsimp only [s]
    rw [Complex.star_def, Complex.conj_ofReal]
  have realScale : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
    rw [← mul_inv_rev, Real.mul_self_sqrt hr, inv_mul_cancel₀ rLive]
  have scale : s * s * (r : ℂ) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_one, s] using congrArg Complex.ofReal realScale
  let g := s • f
  have gSupport : chart.cut X x ≫ g ≫ chart.cut Y y = g := by
    simp only [g, Linear.smul_comp, Linear.comp_smul, support]
  have gLive : g ≠ 0 := smul_ne_zero sLive nonzero
  have gSquare : g ≫ D.adjoint g = chart.cut X x := by
    rw [show g = s • f from rfl, map_smulₛₗ, starRingEnd_apply, starS, Linear.smul_comp,
      Linear.comp_smul, smul_smul, square, smul_smul, scale, one_smul]
  have gNondegenerate : g ≫ D.adjoint g = 0 → g = 0 := by
    intro impossible
    exact (chart.cut_ne_zero hX x (gSquare.symm.trans impossible)).elim
  obtain ⟨⟨i, hi⟩, _⟩ := chart.cut_nonzero_arrow D starRead hX hY x y g gSupport gLive gNondegenerate
  refine ⟨r, rPositive, square, i, ?_, ?_⟩
  · exact i.isUnitary_of_adjoint_square D.toComplexDagger (chart.cut_idempotent X x)
      (chart.cut_idempotent Y y) (chart.cut_adjoint D starRead Y y) (hi.symm ▸ gSquare)
  · exact hi

end UnitPointChart

namespace IdempotentCornerIso

end IdempotentCornerIso


namespace UnitPointChart

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type*} (chart : UnitPointChart (C := C) P)
  (D : MonoidalDagger C) (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x))

end UnitPointChart

end SymPlGH.CompactOpening
