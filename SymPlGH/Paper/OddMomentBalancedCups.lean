module

public import SymPlGH.Paper.OddMomentStandardRange
public import SymPlGH.Tensor.Symmetry.Semisimple

/-!
# Balanced cups for a family whose scalars have several minimal projections

Section 43, step *Balanced cups*. The scalars of the family (the maps of the empty string) may have several minimal
projections; a wire is the orthogonal sum of its parts, and the two closed values of a map of a part are numbers
times two minimal projections. For a faithful positive functional `τ` on the scalars a conjugate pair is *balanced*
(`Sph.SphericalAt τ`) if `τ` takes the same value on the two closed values of every map; for the functional with
the value `1` at each minimal projection this is the balance of the print.

* A pair of a wire whose maps to itself are the numbers is balanced after rescaling its cups reciprocally by a
  positive number (`Sph.exists_sphericalAt_simple`), fact (i) for a wire with one simple part.
* An orthogonal sum of balanced pairs is balanced (`Sph.sphericalAt_directSum`), fact (ii) for sums; a wire is the
  orthogonal sum of wires whose maps to themselves are the numbers (`exists_orthogonalDecomposition`), so every wire
  with a dual has balanced cups (`exists_sphericalAt`).
* The balanced pairs are a choice of standard pairs (`balancedStandardPairs`): closed under nested pairs (fact (ii))
  and duals, and they bend every map the same way to the right and to the left, so that the mate of a unitary map is
  unitary (fact (iii), `Sph.rmate_unitary_at`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable (τ : d.toComplexDagger.RowState (𝟙_ C)) [∀ A B : C, FiniteDimensional ℂ (A ⟶ B)]

namespace Sph

/-- **An orthogonal sum of balanced pairs is balanced** (Section 43, fact (ii)). -/
theorem sphericalAt_directSum {X Xb : C} {n : ℕ} {A : Fin n → C} (P : ∀ j, ConjugatePair d (A j))
    (D : OrthDecomp d X n A) (D' : OrthDecomp d Xb n (fun j => (P j).dual)) (hP : ∀ j, SphericalAt τ (P j)) :
    SphericalAt τ (ConjugatePair.directSum P D D') := fun W => by
  rw [lfun_directSum, rfun_directSum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hP j _

/-- The left closed value of a rescaled pair. -/
theorem lfun_scale {X : C} (P : ConjugatePair d X) (a : ℂ) (ha : a ≠ 0) (W : X ⟶ X) :
    lfun (P.scale a ha) W = (a * star a) • lfun P W := by
  have e : d.adjoint (a • P.s) = star a • d.adjoint P.s := by rw [map_smulₛₗ, starRingEnd_apply]
  change (a • P.s) ≫ W ▷ P.dual ≫ d.adjoint (a • P.s) = (a * star a) • (P.s ≫ W ▷ P.dual ≫ d.adjoint P.s)
  rw [e, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul]

/-- The right closed value of a rescaled pair. -/
theorem rfun_scale {X : C} (P : ConjugatePair d X) (a : ℂ) (ha : a ≠ 0) (W : X ⟶ X) :
    rfun (P.scale a ha) W = ((star a)⁻¹ * a⁻¹) • rfun P W := by
  have e : d.adjoint ((star a)⁻¹ • P.r) = a⁻¹ • d.adjoint P.r := by
    rw [map_smulₛₗ, starRingEnd_apply, star_inv₀, star_star]
  change ((star a)⁻¹ • P.r) ≫ P.dual ◁ W ≫ d.adjoint ((star a)⁻¹ • P.r) =
    ((star a)⁻¹ * a⁻¹) • (P.r ≫ P.dual ◁ W ≫ d.adjoint P.r)
  rw [e, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul]

/-- The value of `τ` at the norm of a nonzero vector is a positive real number. -/
theorem state_pos {Y : C} (w : 𝟙_ C ⟶ Y) (hw : w ≠ 0) :
    τ.functional (w ≫ d.adjoint w) = ((τ.functional (w ≫ d.adjoint w)).re : ℂ) ∧
      0 < (τ.functional (w ≫ d.adjoint w)).re := by
  have hs : d.adjoint (w ≫ d.adjoint w) = w ≫ d.adjoint w := by rw [d.adjoint_comp, d.adjoint_adjoint]
  have hh := τ.hermitian (w ≫ d.adjoint w)
  rw [hs] at hh
  have him : (τ.functional (w ≫ d.adjoint w)).im = 0 := by
    have := congrArg Complex.im hh
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  exact ⟨Complex.ext (by simp) (by simpa using him), lt_of_not_ge fun h => hw (state_zero τ w h)⟩

/-- **A wire whose maps to itself are the numbers has balanced cups** (Section 43, fact (i)): its cups rescaled
reciprocally by a positive number. -/
theorem exists_sphericalAt_simple {X : C} (hX : ScalarSimple X) (P : ConjugatePair d X) :
    ∃ Q : ConjugatePair d X, SphericalAt τ Q := by
  have hs : P.s ≠ 0 := fun h => hX.id_ne_zero (eq_zero_of_s P (by rw [id_whiskerRight, Category.comp_id, h]))
  have hr : P.r ≠ 0 := fun h => hX.id_ne_zero (eq_zero_of_r P (by rw [whiskerLeft_id, Category.comp_id, h]))
  have hl1 : lfun P (𝟙 X) = P.s ≫ d.adjoint P.s := by rw [lfun, id_whiskerRight, Category.id_comp]
  have hr1 : rfun P (𝟙 X) = P.r ≫ d.adjoint P.r := by rw [rfun, whiskerLeft_id, Category.id_comp]
  obtain ⟨ea, pa⟩ := state_pos τ P.s hs
  obtain ⟨eb, pb⟩ := state_pos τ P.r hr
  set α := (τ.functional (P.s ≫ d.adjoint P.s)).re
  set β := (τ.functional (P.r ≫ d.adjoint P.r)).re
  set t : ℝ := Real.sqrt (Real.sqrt (β / α))
  have ht : 0 < t := Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos pb pa))
  have ht4 : t * t * (t * t) * α = β := by
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (div_pos pb pa).le]
    field_simp
  have hta : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  refine ⟨P.scale t hta, fun W => ?_⟩
  obtain ⟨c, rfl⟩ := hX.scalar W
  have el : lfun P (c • 𝟙 X) = c • lfun P (𝟙 X) := (lfunL P).map_smul c (𝟙 X)
  have er : rfun P (c • 𝟙 X) = c • rfun P (𝟙 X) := by
    simp only [rfun, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rw [lfun_scale, rfun_scale, map_smul, map_smul, el, er, map_smul, map_smul, hl1, hr1, ea, eb,
    Complex.star_def, Complex.conj_ofReal]
  simp only [smul_eq_mul]
  have e : ((t : ℂ) * t) * ((t : ℂ) * t) * (α : ℂ) = β := by exact_mod_cast ht4
  field_simp
  linear_combination c * e

end Sph

/-- **Every wire with a dual has balanced cups** (Section 43, step *Balanced cups*): in a category with
finite-dimensional spaces of maps, faithful positive functionals, ranges of projections and orthogonal sums, a wire
is the orthogonal sum of wires whose maps to themselves are the numbers, each with a pair, and the sum of their
rescaled pairs is balanced. -/
theorem exists_sphericalAt (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : SymPlGH.Decision.Spaces.Pair.HasOrthSums d) (hpair : ∀ Y : C, Nonempty (ConjugatePair d Y))
    (X : C) : ∃ P : ConjugatePair d X, Sph.SphericalAt τ P := by
  obtain ⟨n, D, hD⟩ := exists_orthogonalDecomposition rows (fun _ => inferInstance) ranges X
  let A : Fin n → C := fun j => (D.label j).val
  have hA : ∀ j, ∃ Q : ConjugatePair d (A j), Sph.SphericalAt τ Q :=
    fun j => Sph.exists_sphericalAt_simple τ (D.label j).property (hpair (A j)).some
  choose Q hQ using hA
  let O : OrthDecomp d X n A :=
    { ι := D.into
      iso := fun j => by rw [← hD j]; exact D.diagonal j
      orth := fun j k hjk => by rw [← hD k]; exact D.offDiagonal j k hjk
      total := by simp only [← hD]; exact D.total }
  obtain ⟨Xb, ⟨O'⟩⟩ := sums n (fun j => (Q j).dual)
  exact ⟨ConjugatePair.directSum Q O O', Sph.sphericalAt_directSum τ Q O O' hQ⟩

/-- **The mate of a unitary map is unitary** for balanced pairs (Section 43, fact (iii)). -/
theorem Sph.rmate_unitary_at {X X' : C} {P : ConjugatePair d X} {P' : ConjugatePair d X'}
    (hP : Sph.SphericalAt τ P) (hP' : Sph.SphericalAt τ P') {T : X ⟶ X'} (h1 : T ≫ d.adjoint T = 𝟙 X)
    (h2 : d.adjoint T ≫ T = 𝟙 X') :
    rmate P P' T ≫ d.adjoint (rmate P P' T) = 𝟙 _ ∧ d.adjoint (rmate P P' T) ≫ rmate P P' T = 𝟙 _ := by
  have adj : ∀ {Y Y' : C} {Q : ConjugatePair d Y} {Q' : ConjugatePair d Y'}, Sph.SphericalAt τ Q →
      Sph.SphericalAt τ Q' → ∀ S : Y ⟶ Y', d.adjoint (rmate Q Q' S) = rmate Q' Q (d.adjoint S) :=
    fun hQ hQ' S => by
      rw [Sph.adjoint_rmate, Sph.rmate_eq_lmate_at _ _ τ hQ' (Sph.sphericalAt_dual τ hQ') hQ]
  rw [adj hP hP', ← Sph.rmate_comp', ← Sph.rmate_comp', h1, h2, Sph.rmate_id, Sph.rmate_id]
  exact ⟨rfl, rfl⟩

variable (d) in
/-- **Balanced cups for every wire** (Section 43, step *Balanced cups*): in a category with finite-dimensional
spaces of maps, faithful positive functionals, ranges of projections and orthogonal sums in which every wire has a
dual, the pairs balanced for the functional of the scalars are a choice of standard pairs. -/
def balancedStandardPairs (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (ranges : HasProjectionRanges d.toComplexDagger) (sums : SymPlGH.Decision.Spaces.Pair.HasOrthSums d)
    (hpair : ∀ Y : C, Nonempty (ConjugatePair d Y)) : StandardPairs d :=
  balancedPairs d (rows (𝟙_ C)) (exists_sphericalAt (rows (𝟙_ C)) rows ranges sums hpair)

end Generic

end SymPlGH.Paper.OddMoment
