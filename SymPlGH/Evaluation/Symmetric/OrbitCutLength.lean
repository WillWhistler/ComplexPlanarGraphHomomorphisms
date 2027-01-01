module

public import SymPlGH.Evaluation.Symmetric.OrbitCutPoints
public import SymPlGH.Evaluation.Symmetric.OrbitRosterLabels
public import SymPlGH.Literature.CompactOpeningDagger
/-!
# The length of an object of the pointed cut category is bounded by its closed values

See Lemma 17.16 (every closed value is preserved) and Section 43 (the code has at most `q` points).

Let `X` be an object of the pointed cut category of a selected orbit with a zigzag pair
`η : 1 → X ⊗ Y`, `ε : Y ⊗ X → 1` whose closed squares `η η†` and `ε† ε` read as constants `c_η`, `c_ε`
on the orbit. For an orthonormal resolution `v_i : L_i → X` by roster labels, the zigzag compressed to
`L_i` (`label_zigzag`) is `u_i ≫ w_i† = 1` with `u_i = λ⁻¹ ≫ ((η ≫ (v_i† ▷ Y)) ▷ L_i) ≫ α` and
`w_i = ρ⁻¹ ≫ (L_i ◁ ((Y ◁ v_i) ≫ ε)†)`. Their squares are the closed squares of `a_i = η ≫ (v_i† ▷ Y)` read
at the left point `x_i` of `L_i` and of `b_i = (Y ◁ v_i) ≫ ε` read at the right point `y_i`
(`rosterCut_whiskerRight_square`, `rosterCut_whiskerLeft_square`), so `1 ≤ A_i B_i` by Cauchy–Schwarz
(`one_le_of_comp_adjoint_eq_id`) and `A_i + B_i ≥ 2`. At every point the closed squares of the `a_i` sum to
`c_η` and those of the `b_i` to `c_ε`, each term nonnegative; grouping the labels by their points gives
`len X ≤ |orbit| (c_η + c_ε) / 2` (`orbitRoster_len_le_of_zigzag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v w

section OrbitCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance orbitLengthCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitLengthCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitLengthCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance orbitLengthResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "P₀" => orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance orbitLengthCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance orbitLengthMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance orbitLengthPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orbitLengthLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orbitLengthKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orbitLengthKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orbitLengthKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orbitLengthKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitLengthProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- **A closed square read at the left point of a roster cut is a nonnegative real.** -/
theorem orbitCutRead_square_left
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : letI := S.finiteLabels
      letI := (act)
      (completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
        S.labels.unitIso S.labels.tensorIso S.point).ArrowRoster
        (completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
          S.labels.unitIso S.labels.tensorIso S.point)) {Y : OC} (ρ : 𝟙_ (OC) ⟶ Y) :
    ∃ t : ℝ, 0 ≤ t ∧ orbitCutRead S (ρ ≫ (DC).adjoint ρ) r.1.as.val = t := by
  let := S.finiteLabels
  let := (act)
  obtain ⟨t, ht, he⟩ := (P₀ squares).positive r _ ((λ_ ((P₀ squares).obj r)).inv ≫ (ρ ▷ (P₀ squares).obj r))
  have h := rosterCut_whiskerRight_square S squares r ρ
  rw [he] at h
  exact ⟨t, ht, ((smul_left_injective ℂ ((P₀ squares).id_ne r)) h).symm⟩

end OrbitCut

end SymPlGH.Evaluation.Symmetric
