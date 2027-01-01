module

public import SymPlGH.Evaluation.Symmetric.RosterPairAction
public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.PairGradeSupport

/-!
# The pair support of the grade factors at the labels of a fermion of the cut

See Lemmas 17.16 and 17.27. At the pointed cut category of a selected orbit with a
fermion, let a family of endomorphisms `gr t` vanish between the roster cuts `x, z` unless `z` is the roster shift of
`x` by a label of grade `tg t`. Then the family has the pair support of the grades `tg` at the labels over the pairs
(`cutFermion_pairGradeSupport`), for the action of the grades on the pairs (`rosterPairAction`): the pair of a label
`(a, s)` over the pairs is `a` for both exponents, and a roster shift by a label of grade `g` moves the pairs by `g`
(`rosterPairAction_shift`).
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
  {Γ : Type} [CommGroup Γ] (grade : Ab → Γ) (hgrade : ∀ a b, grade (a * b) = grade a * grade b)
  (fl : Ab) (hker : ∀ a b, grade a = grade b → a = b ∨ a = fl * b) (hcomm : ∀ a b : Ab, a * b = b * a)
  (φ : Γ → Ab) (hφ : ∀ g, grade (φ g) = g)
  (hσe : (orbitRosterPointed S squares).labelShift cf.square =
    (letI := S.finiteLabels; letI := (act); rosterShift S fl))

/-- **A family with the label supports of grades at the roster has the pair support of the grades at the labels over
the pairs** (Lemma 17.16): when `gr t` vanishes between the roster cuts `x, z` unless `z` is the roster shift of
`x` by a label of grade `tg t`, it kills every arrow `(a, s) → X ⊗ (c, s')` over the pairs with `c ≠ tg t • a`. -/
theorem cutFermion_pairGradeSupport {X : OC} {D : ℕ} (gr : Fin D → (X ⟶ X)) (tg : Fin D → Γ)
    (hf : ∀ (t : Fin D) (x z : OrbitRoster S)
      (w : (orbitRosterPointed S squares).obj x ⟶ X ⊗ (orbitRosterPointed S squares).obj z),
      (∀ y : Ab, grade y = tg t → z ≠ (letI := S.finiteLabels; letI := (act); rosterShift S y x)) →
        w ≫ (gr t ▷ (orbitRosterPointed S squares).obj z) = 0) :
    letI := rosterPairAction S squares grade hgrade fl hker hcomm φ hφ _ _ hσe
    cf.labels.PairGradeSupport gr tg := by
  intro t a c s s' u hc
  let e := (orbitRosterPointed S squares).fermionSplit cf.square cf.free
  refine hf t (e (a, s)) (e (c, s')) u fun y hy he => hc ?_
  have hpair : ∀ ℓ : cf.Pairs × Bool, Quotient.mk (Ordinary.pairSetoid _ _) (e ℓ) = ℓ.1 := fun ℓ =>
    congrArg Prod.fst ((Ordinary.pairSplit _ _ cf.free).apply_symm_apply ℓ)
  have key := rosterPairAction_shift S squares grade hgrade fl hker hcomm φ hφ _
    ((orbitRosterPointed S squares).labelShift_labelShift cf.square) hσe y (e (a, s))
  rw [← he, hpair, hpair, hy] at key
  exact key

end SymPlGH.Evaluation.Symmetric
