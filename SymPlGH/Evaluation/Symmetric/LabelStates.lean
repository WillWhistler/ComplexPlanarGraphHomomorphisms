module

public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# Labelled states of a pointed dagger category

See Lemma 17.16. The Hom spaces of the regular weak fibre are
Hilbert spaces: for a label `a` with scalar endomorphisms, the scalar of `g ≫ f†` is an inner
product on `Hom(a, X)`, positive and definite because every object resolves through labels
by isometries.

* `PointedLabels d Lab`: labels with scalar endomorphisms, no arrows between distinct labels,
  nonzero identities, and orthonormal resolutions of every object through labels;
* `PointedLabels.coeff`: the scalar of an endomorphism of a label;
* `PointedLabels.rowState`: the scalar as a faithful positive functional (`RowState`), so that
  `Hom(a, X)` is an inner product space (`RowState.Vectors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]

/-- **Labels of a pointed dagger category** (Lemma 17.16). -/
structure PointedLabels (d : MonoidalDagger Q) (Lab : Type) where
  obj : Lab → Q
  scalar : ∀ a (f : obj a ⟶ obj a), ∃ c : ℂ, f = c • 𝟙 _
  off : ∀ {a b : Lab}, a ≠ b → ∀ f : obj a ⟶ obj b, f = 0
  id_ne : ∀ a, 𝟙 (obj a) ≠ 0
  resolve : ∀ X : Q, ∃ (n : ℕ) (l : Fin n → Lab) (v : ∀ i, obj (l i) ⟶ X),
    (∀ i, v i ≫ d.adjoint (v i) = 𝟙 _) ∧ ∑ i, d.adjoint (v i) ≫ v i = 𝟙 X

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- Scalar multiples of the identity of a label determine the scalar. -/
theorem smul_id_injective (a : Lab) {c c' : ℂ} (h : c • 𝟙 (P.obj a) = c' • 𝟙 (P.obj a)) : c = c' :=
  smul_left_injective ℂ (P.id_ne a) h

/-- The scalar of an endomorphism of a label. -/
def coeff (a : Lab) (f : P.obj a ⟶ P.obj a) : ℂ := (P.scalar a f).choose

/-- Every endomorphism of a label is its coefficient times the identity. -/
theorem coeff_spec (a : Lab) (f : P.obj a ⟶ P.obj a) : f = P.coeff a f • 𝟙 _ :=
  (P.scalar a f).choose_spec

/-- The coefficient of `c` times the identity is `c`. -/
theorem coeff_eq (a : Lab) {f : P.obj a ⟶ P.obj a} {c : ℂ} (h : f = c • 𝟙 _) : P.coeff a f = c :=
  P.smul_id_injective a ((P.coeff_spec a f).symm.trans h)

/-- The scalar as a linear functional. -/
def coeffLinear (a : Lab) : (P.obj a ⟶ P.obj a) →ₗ[ℂ] ℂ where
  toFun := P.coeff a
  map_add' f g := P.coeff_eq a (by
    rw [add_smul, ← P.coeff_spec, ← P.coeff_spec])
  map_smul' r f := P.coeff_eq a (by
    rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← P.coeff_spec])

/-- The adjoint of `c` times the identity is `star c` times the identity. -/
theorem adjoint_smul_id (a : Lab) (c : ℂ) :
    d.adjoint (c • 𝟙 (P.obj a)) = star c • 𝟙 (P.obj a) := by
  rw [map_smulₛₗ, d.adjoint_id]
  rfl

/-- An arrow between labels has a nonnegative square, zero only for the zero arrow. -/
theorem square_label {a b : Lab} (g : P.obj a ⟶ P.obj b) :
    ∃ r : ℝ, 0 ≤ r ∧ g ≫ d.adjoint g = (r : ℂ) • 𝟙 _ ∧ (r = 0 → g = 0) := by
  by_cases h : a = b
  · subst h
    obtain ⟨c, rfl⟩ := P.scalar a g
    refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_, fun h0 => ?_⟩
    · rw [P.adjoint_smul_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      congr 1
      rw [mul_comm]
      exact (Complex.normSq_eq_conj_mul_self).symm
    · rw [Complex.normSq_eq_zero.mp h0, zero_smul]
  · refine ⟨0, le_refl 0, ?_, fun _ => P.off h g⟩
    rw [P.off h g, Limits.zero_comp, Complex.ofReal_zero, zero_smul]

/-- The square of an arrow from a label, resolved through labels. -/
theorem square_resolved (a : Lab) {X : Q} (f : P.obj a ⟶ X) :
    ∃ (n : ℕ) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) ∧
      f ≫ d.adjoint f = (∑ i, (r i : ℂ)) • 𝟙 _ ∧ ((∀ i, r i = 0) → f = 0) := by
  obtain ⟨n, l, v, iso, total⟩ := P.resolve X
  choose r rnn rsq rzero using fun i => P.square_label (f ≫ d.adjoint (v i))
  refine ⟨n, r, rnn, ?_, fun all => ?_⟩
  · calc f ≫ d.adjoint f = f ≫ (∑ i, d.adjoint (v i) ≫ v i) ≫ d.adjoint f := by
          rw [total, Category.id_comp]
      _ = ∑ i, (f ≫ d.adjoint (v i)) ≫ d.adjoint (f ≫ d.adjoint (v i)) := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [d.adjoint_comp, d.adjoint_adjoint]
          simp only [Category.assoc]
      _ = _ := by
          simp only [rsq, Finset.sum_smul]
  · calc f = f ≫ 𝟙 X := (Category.comp_id f).symm
      _ = ∑ i, (f ≫ d.adjoint (v i)) ≫ v i := by
          rw [← total, Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [rzero i (all i), Limits.zero_comp]

/-- **The inner product of the fibre** (Lemma 17.16): the scalar of `g ≫ f†` on `Hom(a, X)`. -/
def rowState (a : Lab) : d.toComplexDagger.RowState (P.obj a) where
  functional := P.coeffLinear a
  hermitian f := by
    change P.coeff a (d.adjoint f) = star (P.coeff a f)
    apply P.coeff_eq
    conv_lhs => rw [P.coeff_spec a f]
    exact P.adjoint_smul_id a _
  positive X f := by
    obtain ⟨n, r, rnn, sq, _⟩ := P.square_resolved a f
    change 0 ≤ (P.coeff a (f ≫ d.adjoint f)).re
    rw [P.coeff_eq a sq, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => rnn i
  faithful X f h := by
    obtain ⟨n, r, rnn, sq, zero⟩ := P.square_resolved a f
    change P.coeff a (f ≫ d.adjoint f) = 0 at h
    rw [P.coeff_eq a sq, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
    exact zero fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => rnn i).mp h i (Finset.mem_univ i)

end PointedLabels

end SymPlGH.Evaluation.Symmetric
