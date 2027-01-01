module

public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterFermionPoint
public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.OrbitCutPoints

/-!
# The closed scalars at the labels of a fermion of the cut depend only on the pair

Lemma 17.19, Lemma 17.16 (the fermion moves every label but
no unit point), Theorem 17.1. A closed scalar acts on a roster cut from the left by its value at the left unit
point of the cut (`rosterCut_leftUnit`). At the labels `(a, s)` over the pairs of a fermion of the cut, the label
`(a, true)` is the roster shift of `(a, false)` by the label `fl` of the fermion, and when the unit actions agree on
`fl` that shift keeps the left unit point (`rosterLeftPoint_shift_of_central`). So the coefficient of a closed scalar
at `(a, s)` is its value at the left unit point of `(a, false)`, for both exponents (`cutFermion_closedScalar_point`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
  (cf : CutFermion S squares)

/-- **The left unit point of a pair of a fermion of the cut**: that of its label of exponent `0`. -/
def cutFermionLeftPoint (a : cf.Pairs) : OrbitPoint S :=
  rosterLeftPoint S ((orbitRosterPointed S squares).fermionSplit cf.square cf.free (a, false))

/-- **The closed scalars at the labels over the pairs depend only on the left unit point of the
pair** (Lemmas 17.19 and 17.16) when the fermion moves the roster cuts as the roster shift by a
label `fl` on which the unit actions
agree: the coefficient of a closed scalar `E` at `(a, s)` is the value of `E` at the left unit point of the pair `a`.
-/
theorem cutFermion_closedScalar_point (fl : Ab)
    (hσe : (orbitRosterPointed S squares).labelShift cf.square =
      (letI := S.finiteLabels; letI := (act); rosterShift S fl))
    (hcent : OrbitUnitCentral S (S.labels.obj fl)) (E : 𝟙_ OC ⟶ 𝟙_ OC) (b : cf.Pairs × Bool) :
    cf.labels.coeff b ((λ_ (cf.labels.obj b)).inv ≫ (E ▷ cf.labels.obj b) ≫ (λ_ (cf.labels.obj b)).hom) =
      orbitCutRead S E (cutFermionLeftPoint S squares cf b.1) := by
  let := S.finiteLabels
  let := (act)
  let e := (orbitRosterPointed S squares).fermionSplit cf.square cf.free
  have hpt : rosterLeftPoint S (e b) = cutFermionLeftPoint S squares cf b.1 := by
    obtain ⟨a, s⟩ := b
    cases s
    · rfl
    · have h1 : e (a, true) = rosterShift S fl (e (a, false)) := by
        have h := (orbitRosterPointed S squares).labelShift_fermionSplit cf.square cf.free (a, false)
        rw [hσe] at h
        exact h.symm
      change rosterLeftPoint S (e (a, true)) = rosterLeftPoint S (e (a, false))
      rw [h1]
      exact rosterLeftPoint_shift_of_central S fl hcent (e (a, false))
  rw [← hpt]
  exact PointedLabels.coeff_eq _ _ (rosterCut_leftUnit S squares (e b) E)

/-- **The closed scalars at the labels over the pairs depend only on the left unit point of the pair**, in the form
of the hypothesis of the loop readings over the pairs: for every closed scalar there is a function of the points whose
value at the point of the pair of a label is the coefficient of the scalar at the label. -/
theorem cutFermion_hsc (fl : Ab)
    (hσe : (orbitRosterPointed S squares).labelShift cf.square =
      (letI := S.finiteLabels; letI := (act); rosterShift S fl))
    (hcent : OrbitUnitCentral S (S.labels.obj fl)) :
    ∀ E : 𝟙_ OC ⟶ 𝟙_ OC, ∃ g : OrbitPoint S → ℂ, ∀ b : cf.Pairs × Bool,
      cf.labels.coeff b ((λ_ (cf.labels.obj b)).inv ≫ (E ▷ cf.labels.obj b) ≫ (λ_ (cf.labels.obj b)).hom) =
        g (cutFermionLeftPoint S squares cf b.1) :=
  fun E => ⟨orbitCutRead S E, cutFermion_closedScalar_point S squares cf fl hσe hcent E⟩

end SymPlGH.Evaluation.Ordinary.Palette
