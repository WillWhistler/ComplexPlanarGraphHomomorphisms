module

public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre
public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReadings

/-!
# The readings of maps of code legs at a label factor through its left unit point

See Lemmas 17.19 and 17.26.

In the regular fibre of a reading whose code letter carries opened points, the opened points of a word at a label
are the coordinates of the joined point state `λ⁻¹ ≫ (p_w ▷ a)` (`ptW_opened`). So the reading of a map `N` of code
legs at the points `w` and the label `a` is the conjugate of the scalar by which the closed map `p_w ≫ N` acts on the
label from the left (`rval_opened`). In the pointed cut category of a selected orbit a closed scalar acts on a roster
label by its value at the left unit point of the label (`rosterCut_leftUnit`), so the reading depends on the label
only through its left unit point (`cut_rval_through_points`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix InnerProductSpace

universe u v

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The point state of a word**: the opened points on the code letters, joined through the comparisons of the
reading, the unit on the empty word, zero on the other letters. -/
def pointState : ∀ X : Word (Option ι), PIdx D X → (𝟙_ Q ⟶ R.w X)
  | .empty, _ => R.e₀.inv
  | .letter none, i => O.pt i
  | .letter (some _), _ => 0
  | .tensor X Y, i => (λ_ (𝟙_ Q)).inv ≫ (pointState X i.1 ⊗ₘ pointState Y i.2) ≫ (R.e X Y).inv

/-- The join of the point vectors of two point states is the point vector of the joined point state. -/
theorem join_pointState {X Y : Q} (a : Lab) (p : 𝟙_ Q ⟶ X) (q : 𝟙_ Q ⟶ Y) :
    P.joinHom ((λ_ (P.obj a)).inv ≫ (p ▷ P.obj a)) ((λ_ (P.obj a)).inv ≫ (q ▷ P.obj a)) =
      (λ_ (P.obj a)).inv ≫ (((λ_ (𝟙_ Q)).inv ≫ (p ⊗ₘ q)) ▷ P.obj a) := by
  unfold PointedLabels.joinHom
  rw [MonoidalCategory.tensorHom_def]
  monoidal

variable {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : PlainPalette (R.regularFibre P) line neutral evenSort reader)

/-- **The opened points of a word in the regular fibre are the coordinates of the joined point state.** -/
theorem ptW_opened : ∀ (X : Word (Option ι)) (a : Lab) (i : PIdx D X),
    ptW (R.openedCodeFibre P O PP) X a i =
      GeneratedReading.coord (R.basis P X a a)
        ((P.rowState a).vector _ ((λ_ (P.obj a)).inv ≫ (pointState R O X i ▷ P.obj a)))
  | .empty, a, i => by
    funext k
    change P.Idx a (R.w .empty ⊗ P.obj a) at k
    have hk : k = R.unitPt P a := by
      apply Fin.ext
      have h1 : (k : ℕ) < Module.finrank ℂ (P.Vec a (R.w .empty ⊗ P.obj a)) := k.isLt
      have h2 : Module.finrank ℂ (P.Vec a (R.w .empty ⊗ P.obj a)) = 1 := by
        simp [R.finrank_empty P a a]
      change (k : ℕ) = 0
      omega
    subst hk
    change (Pi.single (R.unitPt P a) (1 : ℂ) : P.Idx a (R.w .empty ⊗ P.obj a) → ℂ) (R.unitPt P a) =
      inner ℂ (R.basis P .empty a a (R.unitPt P a)) _
    rw [R.basis_empty, Pi.single_eq_same]
    exact (R.unitVecW_inner P a).symm
  | .letter none, a, i => rfl
  | .letter (some y), a, i => by
    funext k
    change (0 : P.Idx a (R.w (.letter (some y)) ⊗ P.obj a) → ℂ) k = inner ℂ _ _
    rw [show pointState R O (.letter (some y)) i = 0 from rfl, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero, map_zero, inner_zero_right]
    rfl
  | .tensor X Y, a, i => by
    change R.fibreJ P X Y a a *ᵥ relTensorVec a (ptW (R.openedCodeFibre P O PP) X a i.1)
      (ptW (R.openedCodeFibre P O PP) Y a i.2) = _
    rw [ptW_opened X a i.1, ptW_opened Y a i.2, R.fibreJ_mulVec, GeneratedReading.decode_coord,
      GeneratedReading.decode_coord, R.joinV_apply]
    congr 2
    rw [join_pointState P a (pointState R O X i.1) (pointState R O Y i.2)]
    change _ = (λ_ (P.obj a)).inv ≫ (((λ_ (𝟙_ Q)).inv ≫ (pointState R O X i.1 ⊗ₘ pointState R O Y i.2) ≫
      (R.e X Y).inv) ▷ P.obj a)
    simp only [comp_whiskerRight, Category.assoc]

/-- **The reading of a map of code legs at the opened points** is the conjugate of the scalar by which the closed
map `p_w ≫ N` acts on the label from the left. -/
theorem rval_opened {X : Word (Option ι)} (a : Lab) (N : Mat F.dim X .empty) (hN : N ∈ F.homSpan X .empty)
    (w : PIdx D X) :
    rval (R.openedCodeFibre P O PP) a N hN w =
      star (P.coeff a ((λ_ (P.obj a)).inv ≫ ((pointState R O X w ≫ R.G ⟨N, hN⟩ ≫ R.e₀.hom) ▷ P.obj a) ≫
        (λ_ (P.obj a)).hom)) := by
  set E : 𝟙_ Q ⟶ 𝟙_ Q := pointState R O X w ≫ R.G ⟨N, hN⟩ ≫ R.e₀.hom with hE
  have hsc : (λ_ (P.obj a)).inv ≫ (E ▷ P.obj a) =
      P.coeff a ((λ_ (P.obj a)).inv ≫ (E ▷ P.obj a) ≫ (λ_ (P.obj a)).hom) • (λ_ (P.obj a)).inv := by
    conv_lhs => rw [← Category.comp_id ((λ_ (P.obj a)).inv ≫ (E ▷ P.obj a)), ← Iso.hom_inv_id (λ_ (P.obj a)),
      ← Category.assoc, Category.assoc (λ_ (P.obj a)).inv,
      P.coeff_spec a ((λ_ (P.obj a)).inv ≫ (E ▷ P.obj a) ≫ (λ_ (P.obj a)).hom)]
    rw [Linear.smul_comp, Category.id_comp]
  have hvec : (λ_ (P.obj a)).inv ≫ ((pointState R O X w ≫ R.G ⟨N, hN⟩) ▷ P.obj a) =
      P.coeff a ((λ_ (P.obj a)).inv ≫ (E ▷ P.obj a) ≫ (λ_ (P.obj a)).hom) •
        ((λ_ (P.obj a)).inv ≫ (R.e₀.inv ▷ P.obj a)) := by
    have e : pointState R O X w ≫ R.G ⟨N, hN⟩ = E ≫ R.e₀.inv := by
      rw [hE, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e, comp_whiskerRight, ← Category.assoc, hsc, Linear.smul_comp]
  unfold rval
  change star ((R.fibreMap P ⟨N, hN⟩ a a *ᵥ ptW (R.openedCodeFibre P O PP) X a w) (R.unitPt P a)) = _
  rw [ptW_opened, R.fibreMap_mulVec, GeneratedReading.decode_coord, ComplexDagger.RowState.right_vector, Category.assoc,
    ← comp_whiskerRight, hvec, map_smul]
  congr 1
  change inner ℂ (R.basis P .empty a a (R.unitPt P a)) (_ • R.unitVecW P a) = _
  rw [R.basis_empty, inner_smul_right, R.unitVecW_inner, mul_one]

end Generic

/-! ## At the pointed cut category of a selected orbit -/

section Cut

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance cutReadingsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutReadingsCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutReadingsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutReadingsResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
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

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance cutReadingsCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance cutReadingsMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance cutReadingsPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance cutReadingsLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (Oq)`. -/
local instance cutReadingsKaroubiMonoidal : MonoidalCategory (Karoubi (Oq)) := IdempotentCompletion.monoidal
/-- `Karoubi (Oq)` is a `ℂ`-linear category. -/
local instance cutReadingsKaroubiLinear : Linear ℂ (Karoubi (Oq)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (Oq)` is additive in each variable. -/
local instance cutReadingsKaroubiPreadditive : MonoidalPreadditive (Karoubi (Oq)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (Oq)` is `ℂ`-linear in each variable. -/
local instance cutReadingsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (Oq)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutReadingsProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- **The unit points of the selected orbit**, the minimal projections of the closed scalars of the pointed cut
category. -/
abbrev OrbitPoint : Type :=
  letI := S.finiteLabels
  letI := (act)
  MulAction.orbit Ab S.point

/-- **The left unit point of a roster label**: the unit point acting on the label from the left. -/
def rosterLeftPoint (r : OrbitRoster S) : OrbitPoint S :=
  letI := S.finiteLabels
  letI := (act)
  (show (Lq).ArrowRoster (chart) from r).1.as.val

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
    ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
  {ι : Type} {F : Alphabet (Option ι)}
  (R : GeneratedReading (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point) F) {D : ℕ}
  (Op : OpenedPoints (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point) (R.w (.letter none)) D)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : PlainPalette (orbitCutRegularFibre S squares R) line neutral evenSort reader)

/-- **The code fibre of the opened points at the pointed cut category**, over the roster. -/
def cutCodeFibre : CodeFibre (PlainPalette.toLabelled PP) D :=
  letI := S.finiteLabels
  haveI : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  R.openedCodeFibre (orbitRosterPointed S squares) Op PP

/-- **The readings of a map of code legs depend on the label only through its left unit point** (Lemma 17.19,
the value `d_y` at the unit point `y`): at the points `w` the reading at a roster label is the conjugate of the value,
at the left unit point of the label, of the closed scalar `p_w ≫ N` of the pointed cut category. -/
theorem cut_rval_through_points {X : Word (Option ι)} (M : Mat F.dim X .empty) (hM : M ∈ F.homSpan X .empty)
    (w : PIdx D X) :
    ∃ f : OrbitPoint S → ℂ, ∀ b, rval (cutCodeFibre S squares R Op PP) b M hM w = f (rosterLeftPoint S b) := by
  let := S.finiteLabels
  have : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  let E : 𝟙_ OC ⟶ 𝟙_ OC := pointState R Op X w ≫ R.G ⟨M, hM⟩ ≫ R.e₀.hom
  refine ⟨fun y => star (orbitCutRead S E y), fun b => ?_⟩
  have h := rval_opened (orbitRosterPointed S squares) R Op PP b M hM w
  refine h.trans (congrArg star ?_)
  apply PointedLabels.coeff_eq
  exact rosterCut_leftUnit S squares b E

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
