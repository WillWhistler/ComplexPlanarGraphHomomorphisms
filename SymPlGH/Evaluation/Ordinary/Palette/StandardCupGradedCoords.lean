module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupCoords

/-!
# The coefficients of a standard graded cup on the points of a projection

Lemma 17.16 (the native duality of `V` decomposes along the simple summands into solutions of the conjugate
equations, each of norm one), Lemma 17.19.

Let `u` be orthonormal points of the object of a word `A` with total projection `E = ∑ u_a^* u_a`, and let the read
cup `ω` be graded by `E`, `ω (E ⊗ 1) = ω (1 ⊗ E)`. Bending the arrow of a point by the cup at a label gives an arrow
supported by `E` (`bendHom_pointArrow_supp`), so it expands along the arrows of the points. When the cup is standard,
bending is antiunitary, and its coefficients `C` on the points are unitary (`CupStandard.coord_unitary_of_graded`):
`(C^* C)_(b b') = ∑_a ⟨β v_b, v_a⟩ ⟨v_a, β v_b'⟩ = ⟨β v_b, β v_b'⟩ = ⟨v_b', v_b⟩`. Unlike
`CupStandard.coord_unitary`, the fibre at the label need not be supported by `E`.

The cup of a product and a unit absorbing both factors into a self-adjoint projection fixing the unit is graded by
the projection (`cup_graded_of_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary
open scoped Matrix BigOperators InnerProductSpace

universe u v

/-! ## Graded cups of graded products -/

section Grading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [MonoidalCategory Q] [MonoidalPreadditive Q] {V : Q}
  [Linear ℂ Q] (d : MonoidalDagger Q)

/-- **The cup of a product and a unit is graded by a projection absorbing both factors**: if a self-adjoint `Π`
fixes the unit `η` and `(Π ⊗ 1) μ Π = (Π ⊗ Π) μ = (1 ⊗ Π) μ Π`, then `η μ^* (Π ⊗ 1) = η μ^* (1 ⊗ Π)`. -/
theorem cup_graded_of_absorb (μ : V ⊗ V ⟶ V) (η : 𝟙_ Q ⟶ V) (Pr : V ⟶ V) (hadj : d.adjoint Pr = Pr)
    (hη : η ≫ Pr = η) (hl : (Pr ▷ V) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) (hr : (V ◁ Pr) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) :
    (η ≫ d.adjoint μ) ≫ (Pr ▷ V) = (η ≫ d.adjoint μ) ≫ (V ◁ Pr) := by
  have hη' : Pr ≫ d.adjoint η = d.adjoint η := by
    rw [← hadj, ← d.adjoint_comp, hη]
  have h1 : d.adjoint ((η ≫ d.adjoint μ) ≫ (Pr ▷ V)) = ((Pr ⊗ₘ Pr) ≫ μ) ≫ d.adjoint η := by
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerRight, hadj, ← hl]
    simp only [Category.assoc, hη']
  have h2 : d.adjoint ((η ≫ d.adjoint μ) ≫ (V ◁ Pr)) = ((Pr ⊗ₘ Pr) ≫ μ) ≫ d.adjoint η := by
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft, hadj, ← hr]
    simp only [Category.assoc, hη']
  rw [← d.adjoint_adjoint ((η ≫ d.adjoint μ) ≫ (Pr ▷ V)), h1, ← h2, d.adjoint_adjoint]

end Grading

/-! ## Standard graded cups on the points of a projection -/

section Points

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)
  [Fintype Lab] [DecidableEq Lab] {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {A : Word L}
  (ω : F.homSpan .empty (.tensor A A)) {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w A))

/-- The total projection of orthonormal points fixes their adjoints. -/
theorem pointsProj_comp_adjoint (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)
    {E : R.w A ⟶ R.w A} (hsum : ∑ a, d.adjoint (u a) ≫ u a = E) (b : Fin k) :
    E ≫ d.adjoint (u b) = d.adjoint (u b) := by
  rw [← hsum, Preadditive.sum_comp, Finset.sum_eq_single b (fun a _ hab => by
      rw [Category.assoc, horth]
      simp [Ne.symm hab])
    (fun h => absurd (Finset.mem_univ b) h), Category.assoc, horth]
  simp

/-- **The bent arrow of a point is supported by the projection of the points** when the cup is graded by it. -/
theorem bendHom_pointArrow_supp (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)
    {E : R.w A ⟶ R.w A} (hsum : ∑ a, d.adjoint (u a) ≫ u a = E)
    (hgr : readCup R ω ≫ (E ▷ R.w A) = readCup R ω ≫ (R.w A ◁ E)) (l : Lab) (b : Fin k) :
    bendHom P R ω (pointArrow P l (u b)) ≫ (E ▷ P.obj l) = bendHom P R ω (pointArrow P l (u b)) := by
  have hE : (E ▷ P.obj l) ≫ d.adjoint (pointArrow P l (u b)) = d.adjoint (pointArrow P l (u b)) := by
    rw [adjoint_pointArrow, ← comp_whiskerRight_assoc, pointsProj_comp_adjoint R u horth hsum b]
  unfold bendHom
  simp only [Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hgr,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, hE]

/-- **The coefficients of a standard graded cup on orthonormal points are unitary** (Lemmas 17.16 and 17.19): if the
cup `ω` is standard in the regular fibre, `u` are orthonormal points of the object of `A` with total projection
`E`, the read cup is graded by `E`, and it has the coefficient `C a b` on the tensor of the points `a` and `b`,
then `C` is unitary. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.CupStandard.coord_unitary_of_graded
    (hstd : CupStandard (R.regularFibre P) ω)
    (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) (E : R.w A ⟶ R.w A)
    (hsum : ∑ a, d.adjoint (u a) ≫ u a = E)
    (hgr : readCup R ω ≫ (E ▷ R.w A) = readCup R ω ≫ (R.w A ◁ E)) (l : Lab) (C : Matrix (Fin k) (Fin k) ℂ)
    (hC : ∀ a b, readCup R ω ≫ d.adjoint (OpenedPoints.tensorPt (u a) (u b)) = C a b • 𝟙 _) : C * Cᴴ = 1 := by
  have hβ := inner_map_map_of_antiMatrix (R.basis P A l l) (bendAnti P R ω l)
    ((cupComp_eq_antiMatrix P R ω l) ▸ (hstd l l).2)
  have hon := pointArrow_orthonormal P R u horth l
  have hCv : ∀ a b, ⟪(P.rowState l).vector _ (pointArrow P l (u a)),
      bendAnti P R ω l ((P.rowState l).vector _ (pointArrow P l (u b)))⟫_ℂ = C a b := fun a b => by
    rw [inner_pointArrow_bend, hC, unitScalar_whisker]
    exact P.coeff_eq l rfl
  have hspan : ∀ b, ∃ c : Fin k → ℂ, bendAnti P R ω l ((P.rowState l).vector _ (pointArrow P l (u b))) =
      ∑ a, c a • (P.rowState l).vector _ (pointArrow P l (u a)) := fun b => by
    refine ⟨fun a => P.coeff l (bendHom P R ω (pointArrow P l (u b)) ≫ d.adjoint (pointArrow P l (u a))), ?_⟩
    rw [bendAnti_apply]
    conv_lhs => rw [eq_sum_pointArrow P R u hsum l _ (bendHom_pointArrow_supp P R ω u horth hsum hgr l b)]
    rw [map_sum]
    simp only [map_smul]
  have hpar : ∀ (x : P.Vec l (R.w A ⊗ P.obj l)) (c : Fin k → ℂ),
      ∑ a, ⟪x, (P.rowState l).vector _ (pointArrow P l (u a))⟫_ℂ *
          ⟪(P.rowState l).vector _ (pointArrow P l (u a)),
            ∑ a', c a' • (P.rowState l).vector _ (pointArrow P l (u a'))⟫_ℂ =
        ⟪x, ∑ a', c a' • (P.rowState l).vector _ (pointArrow P l (u a'))⟫_ℂ := by
    intro x c
    have hva : ∀ a, ⟪(P.rowState l).vector _ (pointArrow P l (u a)),
        ∑ a', c a' • (P.rowState l).vector _ (pointArrow P l (u a'))⟫_ℂ = c a := fun a => by
      rw [inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.mp hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [hva, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hCC : Cᴴ * C = 1 := by
    ext b b'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply]
    have e : ∀ a, star (C a b) * C a b' =
        ⟪bendAnti P R ω l ((P.rowState l).vector _ (pointArrow P l (u b))),
          (P.rowState l).vector _ (pointArrow P l (u a))⟫_ℂ *
        ⟪(P.rowState l).vector _ (pointArrow P l (u a)),
          bendAnti P R ω l ((P.rowState l).vector _ (pointArrow P l (u b')))⟫_ℂ := fun a => by
      rw [← hCv a b, ← hCv a b', Complex.star_def, inner_conj_symm]
    simp only [e]
    obtain ⟨c, hc⟩ := hspan b'
    rw [hc, hpar, ← hc, hβ, orthonormal_iff_ite.mp hon]
    by_cases h : b = b'
    · subst h
      simp
    · simp [h, Ne.symm h]
  exact mul_eq_one_comm.mp hCC

end Points

end SymPlGH.Evaluation.Ordinary.Palette
