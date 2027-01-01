module

public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift
public import SymPlGH.Evaluation.Symmetric.RosterAction
public import SymPlGH.Evaluation.Ordinary.FermionPairAction

/-!
# The grades acting on the pairs of the roster of a selected orbit

See Lemmas 17.16 and 17.27 and Section 17. Let the labels commute, and let a map
`φ` from a commutative group into the labels be a section of a multiplicative grade whose kernel is `{1, fl}`. The
roster shifts by the labels of `φ` commute with the roster shift by `fl` and compose by the group law up to it, so the
group acts on the pairs `{r, σ_fl r}` of the roster (`rosterPairAction`). The roster shift by a label of grade `g` moves
the class of a pair by `g` (`rosterPairAction_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitShiftCompletedMonoidal
attribute [local instance] orbitShiftCompletedPreadditive
attribute [local instance] orbitShiftCompletedLinear
attribute [local instance] orbitShiftResolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "PL" => orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] orbitShiftCongruence
attribute [local instance] orbitShiftMonoidal
attribute [local instance] orbitShiftPreadditive
attribute [local instance] orbitShiftLinear
attribute [local instance] orbitShiftKaroubiMonoidal
attribute [local instance] orbitShiftKaroubiLinear
attribute [local instance] orbitShiftKaroubiPreadditive
attribute [local instance] orbitShiftKaroubiMonoidalLinear
attribute [local instance] orbitShiftProjectionMonoidal


variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

include squares in
/-- Two roster shifts compose to the roster shift of the product. -/
theorem rosterShift_comp (a b : Ab) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    rosterShift S a (rosterShift S b r) = rosterShift S (b * a) r := by
  let := S.finiteLabels
  let := (act)
  rw [rosterShift_mul S squares]
  rfl

variable {Γ : Type} [CommGroup Γ] (grade : Ab → Γ) (hgrade : ∀ a b, grade (a * b) = grade a * grade b)
  (fl : Ab) (hker : ∀ a b, grade a = grade b → a = b ∨ a = fl * b) (hcomm : ∀ a b : Ab, a * b = b * a)
  (φ : Γ → Ab) (hφ : ∀ g, grade (φ g) = g)
  (σ : OrbitRoster S → OrbitRoster S) (hσ : ∀ r, σ (σ r) = r)
  (hσe : σ = (letI := S.finiteLabels; letI := (act); rosterShift S fl))

include squares hcomm hσe in
/-- Shifting a roster by a grade commutes with taking the pair of an entry. -/
theorem rosterShift_comm_pair (a : Ab) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    rosterShift S a (σ r) = σ (rosterShift S a r) := by
  let := S.finiteLabels
  let := (act)
  subst hσe
  rw [rosterShift_comp S squares, rosterShift_comp S squares, hcomm]

include squares hcomm hσe in
/-- The roster shift by `fl * a` is the roster shift by `a` followed by the pair partner. -/
theorem rosterShift_fl_mul (a : Ab) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    rosterShift S (fl * a) r = σ (rosterShift S a r) := by
  let := S.finiteLabels
  let := (act)
  subst hσe
  rw [rosterShift_comp S squares, hcomm]

include squares hgrade hker hcomm hφ hσe in
/-- **The grades act on the pairs of the roster** through the roster shifts by the labels of a section of the
grade, when the kernel of the grade is `{1, fl}` and `σ` is the roster shift by `fl`. -/
@[instance_reducible]
def rosterPairAction : MulAction Γ (Ordinary.PairQuot σ hσ) :=
  letI := S.finiteLabels
  letI := (act)
  Ordinary.pairQuotAction σ hσ (fun g => rosterShift S (φ g))
    (fun g r => rosterShift_comm_pair S squares fl hcomm σ hσe (φ g) r)
    (fun r => by
      have g1 : grade 1 = 1 := mul_left_cancel (a := grade 1) (by
        rw [mul_one]
        exact ((congrArg grade (mul_one 1)).symm.trans (hgrade 1 1)).symm)
      rcases hker (φ 1) 1 (by rw [hφ, g1]) with h | h
      · exact Or.inl (by show rosterShift S (φ 1) r = r; rw [h, rosterShift_one]; rfl)
      · exact Or.inr (by show rosterShift S (φ 1) r = σ r; rw [h, mul_one, hσe]))
    (fun g h r => by
      rcases hker (φ (g * h)) (φ h * φ g) (by rw [hφ, hgrade, hφ, hφ, mul_comm]) with e | e
      · exact Or.inl (by
          show rosterShift S (φ (g * h)) r = rosterShift S (φ g) (rosterShift S (φ h) r)
          rw [e, rosterShift_comp S squares])
      · exact Or.inr (by
          show rosterShift S (φ (g * h)) r = σ (rosterShift S (φ g) (rosterShift S (φ h) r))
          rw [e, rosterShift_fl_mul S squares fl hcomm σ hσe, rosterShift_comp S squares]))

/-- **The roster shift by a label of grade `g` moves the class of a pair by `g`.** -/
theorem rosterPairAction_shift (y : Ab) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    Quotient.mk (Ordinary.pairSetoid σ hσ) (rosterShift S y r) =
      (rosterPairAction S squares grade hgrade fl hker hcomm φ hφ σ hσ hσe).smul (grade y)
        (Quotient.mk (Ordinary.pairSetoid σ hσ) r) := by
  let := S.finiteLabels
  let := (act)
  show _ = Quotient.mk (Ordinary.pairSetoid σ hσ) (rosterShift S (φ (grade y)) r)
  rcases hker y (φ (grade y)) (hφ (grade y)).symm with e | e
  · conv_lhs => rw [e]
  · conv_lhs => rw [e]
    rw [rosterShift_fl_mul S squares fl hcomm σ hσe]
    exact Ordinary.pairQuot_mk_flip σ hσ _

end SymPlGH.Evaluation.Symmetric
