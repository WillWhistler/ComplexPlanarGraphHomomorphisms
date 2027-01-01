module

public import SymPlGH.Evaluation.Symmetric.RosterPairAction
public import SymPlGH.Evaluation.Symmetric.ReadingFibreSupport
public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion

/-!
# The fibre over the pairs of a map with the label support of a grade

See Lemmas 17.16 and 17.27 and Section 17. The fibre of an endomorphism vanishes between the labels
outside a relation containing its support (`GeneratedReading.fibreMor_eq_zero_of_rel`). At the pointed cut category
of a selected orbit with a fermion, let a map vanish between the roster cuts `x, z` unless `z` is the roster shift of
`x` by a label of grade `g`. Then its fibre at the labels `(a, false)` and `(c, s)` over the pairs vanishes unless
`c = g • a` for the action of the grades on the pairs (`cutFermion_fibreMor_pairShift`): the pair of a label over the
pairs is its first component (`pairSplit_symm_mk`), and a roster shift by a label of grade `g` moves the pairs by `g`
(`rosterPairAction_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

variable {α : Type} (σ : α → α) (hσ : ∀ x, σ (σ x) = x) (hfree : ∀ x, σ x ≠ x)

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped InnerProductSpace

universe u v

namespace PointedLabels

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {J₀ : Type} (P : PointedLabels d (J₀ × Bool))

/-- **Pair support** of an endomorphism over labels `(c, s)` of pairs: `(f ▷ (c, s))` kills every arrow
`(a, false) → W ⊗ (c, s)` with `c ≠ sh a`. -/
def PairSupport {W : Q} (f : W ⟶ W) (sh : J₀ → J₀) : Prop :=
  ∀ (a c : J₀) (s : Bool) (u : P.obj (a, false) ⟶ W ⊗ P.obj (c, s)), c ≠ sh a → u ≫ (f ▷ P.obj (c, s)) = 0

variable {P} in
/-- Pair support passes to compressions: `ι ≫ T ≫ κ` has the pair support of `T`. -/
theorem PairSupport.conj {W V : Q} {T : V ⟶ V} {sh : J₀ → J₀} (hT : P.PairSupport T sh)
    (i : W ⟶ V) (j : V ⟶ W) : P.PairSupport (i ≫ T ≫ j) sh := by
  intro a c s u hc
  rw [comp_whiskerRight, comp_whiskerRight, ← Category.assoc, ← Category.assoc,
    hT a c s (u ≫ (i ▷ P.obj (c, s))) hc, Limits.zero_comp]

end PointedLabels

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) [DecidableEq Lab]

/-- **The fibre of an endomorphism vanishes between the labels outside a relation containing its support.** -/
theorem fibreMor_eq_zero_of_rel {W : Word L} {f : R.w W ⟶ R.w W} {rel : Lab → Lab → Prop}
    (hf : ∀ (a c : Lab) (u : P.obj a ⟶ R.w W ⊗ P.obj c), ¬ rel a c → u ≫ (f ▷ P.obj c) = 0)
    {a c : Lab} (hc : ¬ rel a c) : R.fibreMor P f a c = 0 := by
  funext i j
  change inner ℂ (R.basis P W a c i) ((P.rowState a).right (f ▷ P.obj c) (R.basis P W a c j)) = 0
  obtain ⟨u, hu⟩ := ((P.rowState a).vector _).surjective (R.basis P W a c j)
  rw [← hu, ComplexDagger.RowState.right_vector, hf a c u hc, map_zero, inner_zero_right]

omit [DecidableEq Lab] in
/-- **The fibre of an endomorphism with pair support** vanishes at the labels `(a, false)` and `(c, s)` with
`c ≠ sh a`. -/
theorem fibreMor_eq_zero_of_pairSupport {J₀ : Type} [DecidableEq J₀] (Pp : PointedLabels d (J₀ × Bool))
    {W : Word L} {f : R.w W ⟶ R.w W} {sh : J₀ → J₀} (hf : Pp.PairSupport f sh) {a c : J₀} (s : Bool)
    (hc : c ≠ sh a) : R.fibreMor Pp f (a, false) (c, s) = 0 := by
  refine R.fibreMor_eq_zero_of_rel Pp (rel := fun ℓ ℓ' => ¬ (ℓ.2 = false ∧ ℓ'.1 ≠ sh ℓ.1))
    (fun ℓ ℓ' u h => ?_) (fun h => h ⟨rfl, hc⟩)
  rcases ℓ with ⟨a', b'⟩
  rcases ℓ' with ⟨c', s'⟩
  obtain ⟨hb, hc'⟩ := not_not.mp h
  subst hb
  exact hf a' c' s' u hc'

end GeneratedReading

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
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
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
  {L : Type} {F : Alphabet L}

end SymPlGH.Evaluation.Symmetric
