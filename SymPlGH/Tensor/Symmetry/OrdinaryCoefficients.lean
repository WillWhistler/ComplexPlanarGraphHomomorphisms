module

public import SymPlGH.Tensor.Symmetry.MatchFunctor
public import SymPlGH.Tensor.Symmetry.Integrality
public import SymPlGH.Tensor.Symmetry.Signs

/-!
# Ordinary coefficients from exchanged cups

Theorem 13.32: exchanged cups are fixed on the generators, with two formal symbols for a letter and its dual
allowed even when they represent the same object; every generator gets an ordinary Hilbert space of its
dimension, and sending the diagrams to the same expressions in `𝒯` is well defined and faithful.

In a symmetric monoidal dagger category with unitary symmetry, a scalar-simple unit with a faithful
positive state, take a family of objects `X i` with conjugate pairs whose cups are exchanged by the
symmetry (`r ≫ c = s`). The letters `(i, true) ↦ X i`, `(i, false) ↦ X̄ i` carry exchanged duals
with caps the adjoint cups (`pairDuals`), every state has a nonnegative squared norm
(`state_norm_nonneg`), the loop values are natural numbers (`pairDim`, `pairDuals_loop`), and the
hypotheses of the matching calculation hold (`pair_match_hyp`). Hence the ordinary matching
category on these dimensions maps faithfully into the category (`pairFunctor`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces (Obj)
open scoped ComplexOrder

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C}

/-- **States have nonnegative squared norms**, for a faithful positive state on the scalar-simple
unit. -/
theorem state_norm_nonneg (unit : ScalarSimple (𝟙_ C)) (row : d.toComplexDagger.RowState (𝟙_ C))
    {Z : C} (t : 𝟙_ C ⟶ Z) (c : ℂ) (h : t ≫ d.adjoint t = c • 𝟙 _) : 0 ≤ c := by
  set φ := row.functional
  have h1 : φ (𝟙 (𝟙_ C)) = star (φ (𝟙 (𝟙_ C))) := by
    rw [← row.hermitian, d.adjoint_id]
  have h1re : 0 ≤ (φ (𝟙 (𝟙_ C))).re := by
    have := row.positive (𝟙_ C) (𝟙 (𝟙_ C))
    rwa [d.adjoint_id, Category.id_comp] at this
  have h1ne : φ (𝟙 (𝟙_ C)) ≠ 0 := by
    intro z
    apply unit.id_ne_zero
    apply row.faithful (𝟙_ C) (𝟙 (𝟙_ C))
    rw [d.adjoint_id, Category.id_comp, z]
  have h1pos : 0 < φ (𝟙 (𝟙_ C)) := by
    have him : (φ (𝟙 (𝟙_ C))).im = 0 := by
      have := congrArg Complex.im h1
      simp at this; linarith
    refine Complex.lt_def.mpr ⟨?_, by simp [him]⟩
    rcases h1re.lt_or_eq with hl | he
    · simpa using hl
    · exact absurd (Complex.ext (by simpa using he.symm) (by simpa using him)) h1ne
  have h2 : φ (t ≫ d.adjoint t) = star (φ (t ≫ d.adjoint t)) := by
    rw [← row.hermitian, d.adjoint_comp, d.adjoint_adjoint]
  have h2nn : 0 ≤ φ (t ≫ d.adjoint t) := by
    have hre := row.positive Z t
    have him : (φ (t ≫ d.adjoint t)).im = 0 := by
      have := congrArg Complex.im h2
      simp at this; linarith
    exact Complex.le_def.mpr ⟨by simpa using hre, by simp [him]⟩
  rw [h, map_smul, smul_eq_mul] at h2nn
  have hc : c = (c * φ (𝟙 (𝟙_ C))) * (φ (𝟙 (𝟙_ C)))⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ h1ne, mul_one]
  rw [hc]
  exact mul_nonneg h2nn (inv_nonneg.mpr h1pos.le)

/-- A state with zero square is zero. -/
theorem state_eq_zero (row : d.toComplexDagger.RowState (𝟙_ C)) {Z : C} (t : 𝟙_ C ⟶ Z)
    (h : t ≫ d.adjoint t = 0) : t = 0 :=
  row.faithful Z t (by rw [h, map_zero])

variable {I : Type} (X : I → C) (P : ∀ i, ConjugatePair d (X i))

/-- The letters of a family with conjugates: `(i, true) ↦ X i`, `(i, false) ↦ X̄ i`. -/
def pairLetter : I × Bool → C
  | (i, true) => X i
  | (i, false) => (P i).dual

variable (unit : ScalarSimple (𝟙_ C))
  (hex : ∀ i, (P i).r ≫ (β_ (P i).dual (X i)).hom = (P i).s)
  (unitary : ∀ A B : C, d.adjoint (β_ A B).hom = (β_ A B).inv)

/-- **The exchanged duals of a family**: cups `s`, `r`, caps their adjoints. -/
def pairDuals : ExchangedDuals (pairLetter X P) where
  s i := (P i).s
  r i := (P i).r
  cs i := d.adjoint (P i).s
  cr i := d.adjoint (P i).r
  loop i := scal unit ((P i).s ≫ d.adjoint (P i).s)
  exch_cup i := hex i
  exch_cap i := by
    change (β_ (X i) (P i).dual).hom ≫ d.adjoint (P i).r = d.adjoint (P i).s
    rw [← hex i, d.adjoint_comp, unitary, SymmetricCategory.braiding_swap_eq_inv_braiding]
  zag_s i := (P i).zag
  zag_r i := (P i).dualPair.zag
  zig_s i := (P i).zig
  zig_r i := (P i).dualPair.zig
  loop_s i := scal_spec unit _

include unitary in
/-- The adjoint of a braiding of letters is the reverse braiding. -/
theorem pairDuals_adjoint_braid (a b : I × Bool) :
    d.adjoint (β_ (pairLetter X P a) (pairLetter X P b)).hom =
      (β_ (pairLetter X P b) (pairLetter X P a)).hom := by
  rw [unitary, ← SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- The adjoint of a cup is the braiding followed by the cap. -/
theorem pairDuals_adjoint_cup (a : I × Bool) :
    d.adjoint ((pairDuals X P unit hex unitary).cup a) =
      (β_ (pairLetter X P a) (pairLetter X P (bar a))).hom ≫ (pairDuals X P unit hex unitary).cap a := by
  obtain ⟨i, b⟩ := a
  cases b
  · change d.adjoint (P i).r = (β_ (P i).dual (X i)).hom ≫ d.adjoint (P i).s
    have hr : (P i).r = (P i).s ≫ (β_ (X i) (P i).dual).hom := by
      rw [← hex i, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
    rw [hr, d.adjoint_comp, unitary, SymmetricCategory.braiding_swap_eq_inv_braiding]
  · change d.adjoint (P i).s = (β_ (X i) (P i).dual).hom ≫ d.adjoint (P i).r
    rw [← hex i, d.adjoint_comp, unitary, SymmetricCategory.braiding_swap_eq_inv_braiding]

variable (row : d.toComplexDagger.RowState (𝟙_ C))

include row in
/-- Each loop value is a natural number. -/
theorem exists_pairDim (i : I) : ∃ k : ℕ, (pairDuals X P unit hex unitary).loop i = k :=
  exists_nat_loop (i, true) (pairDuals X P unit hex unitary) d
    (pairDuals_adjoint_braid X P unitary) (pairDuals_adjoint_cup X P unit hex unitary (i, true))
    (fun t c h => state_norm_nonneg unit row t c h)

/-- **The dimension of a generator**: its loop value, a natural number. -/
def pairDim (i : I) : ℕ := (exists_pairDim X P unit hex unitary row i).choose

/-- The loop value is the pair dimension. -/
theorem pairDuals_loop (i : I) :
    (pairDuals X P unit hex unitary).loop i = pairDim X P unit hex unitary row i :=
  (exists_pairDim X P unit hex unitary row i).choose_spec

/-- **The hypotheses of the matching calculation hold** for a family with exchanged cups. -/
theorem pair_match_hyp :
    MatchHyp (pairDim X P unit hex unitary row) (pairDuals X P unit hex unitary) d where
  loop := pairDuals_loop X P unit hex unitary row
  braid := pairDuals_adjoint_braid X P unitary
  cup := pairDuals_adjoint_cup X P unit hex unitary
  pos t h := state_eq_zero row t h
  one := unit.id_ne_zero

end SymPlGH.Tensor.Symmetry
