module

public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCut
public import SymPlGH.Evaluation.Symmetric.SectorOpenedPoints
public import SymPlGH.Evaluation.Symmetric.OpenedSectorPoints
public import SymPlGH.Evaluation.Symmetric.OpenedPointsMap
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut

/-!
# The opened points of a sector at the pointed cut category

See Lemma 17.16 and Section 17: the object lies in the neutral part, so its even part splits into units with trivial
passage. Let a palette with a monoidal dagger be opened along a central
functor `J'` with a dagger fibre and unitary passages, completed in a tensor-contractive C⋆ norm, and let `S` be a
selected orbit of the completion of its projections. The functor to the pointed cut category is the inclusion into
the opening followed by the functor from the opening (`openedOrbitCut`: the completion, its projections, their
completion, the orbit quotient and its projections), a dagger tensor functor (`openedOrbitCut_daggerTensor`).

* The opened points of a sector `A` from a basis of its fibre orthonormal for the cap (`sectorPoints`) pass to
  complete orthonormal opened points of the image of `A` in the pointed cut category (`sectorCutPoints`).
* Each of them passes the image of the half-braiding of `A` past every object literally (`sectorCutPoints_pass`): the
  sector state passes the half-braiding in the opening (`openedSector_passes_central`), and the functor carries the
  literal passage (`passes_map`).
* Followed by a map `ι` of the palette out of the sector that intertwines the half-braiding of `A` with a map `c`,
  `(ι ▷ W) c = c_(A,W) (W ◁ ι)`, the points pass the image of `c` literally (`sectorCutPoints_pass_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v uS vS w

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.Braided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

local notation "DC" => CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened K passageUnitary) N T
local notation "M" => completedProjectionNorm N
local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OCd" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

section Intertwine

variable {Q : Type*} [Category Q] [MonoidalCategory Q] {Q' : Type*} [Category Q'] [MonoidalCategory Q']

omit [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] in
/-- **A literal passage is carried along an intertwining map**: if a point `x` of `Φ X` passes the image of `h`
literally and `(ι ▷ W) ≫ c = h ≫ (W ◁ ι)`, then `x ≫ Φ ι` passes the image of `c` literally. -/
theorem passes_comp_intertwine (Φ : Q ⥤ Q') [Φ.Monoidal] {X V W : Q} (x : 𝟙_ Q' ⟶ Φ.obj X)
    (h : X ⊗ W ⟶ W ⊗ X) (ι : X ⟶ V) (c : V ⊗ W ⟶ W ⊗ V) (hι : (ι ▷ W) ≫ c = h ≫ (W ◁ ι))
    (hx : (x ▷ Φ.obj W) ≫ Functor.LaxMonoidal.μ Φ X W ≫ Φ.map h ≫ Functor.OplaxMonoidal.δ Φ W X =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (Φ.obj W ◁ x)) :
    ((x ≫ Φ.map ι) ▷ Φ.obj W) ≫ Functor.LaxMonoidal.μ Φ V W ≫ Φ.map c ≫ Functor.OplaxMonoidal.δ Φ W V =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (Φ.obj W ◁ (x ≫ Φ.map ι)) := by
  have e₁ : (Φ.map ι ▷ Φ.obj W) ≫ Functor.LaxMonoidal.μ Φ V W ≫ Φ.map c =
      Functor.LaxMonoidal.μ Φ X W ≫ Φ.map h ≫ Φ.map (W ◁ ι) := by
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Φ.map_comp, ← Φ.map_comp, hι]
  have e₂ : Φ.map (W ◁ ι) ≫ Functor.OplaxMonoidal.δ Φ W V =
      Functor.OplaxMonoidal.δ Φ W X ≫ (Φ.obj W ◁ Φ.map ι) :=
    (Functor.OplaxMonoidal.δ_natural_right _ _ _).symm
  calc ((x ≫ Φ.map ι) ▷ Φ.obj W) ≫ Functor.LaxMonoidal.μ Φ V W ≫ Φ.map c ≫ Functor.OplaxMonoidal.δ Φ W V
      = (x ▷ Φ.obj W) ≫ Functor.LaxMonoidal.μ Φ X W ≫ Φ.map h ≫ Φ.map (W ◁ ι) ≫
          Functor.OplaxMonoidal.δ Φ W V := by
        rw [comp_whiskerRight, Category.assoc, reassoc_of% e₁]
    _ = ((x ▷ Φ.obj W) ≫ Functor.LaxMonoidal.μ Φ X W ≫ Φ.map h ≫ Functor.OplaxMonoidal.δ Φ W X) ≫
          (Φ.obj W ◁ Φ.map ι) := by
        rw [e₂]
        simp only [Category.assoc]
    _ = (λ_ _).hom ≫ (ρ_ _).inv ≫ (Φ.obj W ◁ (x ≫ Φ.map ι)) := by
        rw [hx]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

omit [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] in
/-- **A literal passage through the comparisons of a first functor is carried by the composite with a second.** -/
theorem passes_comp_functor [Preadditive Q'] [Linear ℂ Q'] [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
    {Q'' : Type*} [Category Q''] [MonoidalCategory Q''] [Preadditive Q''] [Linear ℂ Q''] [MonoidalPreadditive Q'']
    [MonoidalLinear ℂ Q''] (I : Q ⥤ Q') [I.Monoidal]
    (Ψ : Q' ⥤ Q'') [Ψ.Monoidal] {K Y : Q} (s : 𝟙_ Q' ⟶ I.obj K) (c : K ⊗ Y ⟶ Y ⊗ K)
    (hs : (s ▷ I.obj Y) ≫ Functor.LaxMonoidal.μ I K Y ≫ I.map c ≫ Functor.OplaxMonoidal.δ I Y K =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (I.obj Y ◁ s)) :
    (((Functor.Monoidal.εIso Ψ).hom ≫ Ψ.map s) ▷ (I ⋙ Ψ).obj Y) ≫ Functor.LaxMonoidal.μ (I ⋙ Ψ) K Y ≫
        (I ⋙ Ψ).map c ≫ Functor.OplaxMonoidal.δ (I ⋙ Ψ) Y K =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((I ⋙ Ψ).obj Y ◁ ((Functor.Monoidal.εIso Ψ).hom ≫ Ψ.map s)) := by
  have h := passes_map Ψ s _ hs
  rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, Functor.comp_map]
  simp only [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Functor.map_comp, Category.assoc] at h
  simp only [Category.assoc]
  exact h

end Intertwine

/-! ## The functor from the opening to the pointed cut category -/

attribute [local instance] openedOrbitCutMonoidal

omit [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- Additive functors compose, with every instance found by unification. -/
alias additive_comp_unif := SymPlGH.Evaluation.Ordinary.Palette.additive_comp_of

/-- The functor from the opening to the pointed cut category is additive. -/
theorem openedOrbitCut_additive : (openedOrbitCut K passageUnitary N S).Additive := by
  have h₂ : N.toCompleted.Additive := inferInstance
  have h₃ : (projectionIncl (DC)).Additive := inferInstance
  have h₄ : (M).toCompleted.Additive := inferInstance
  have h₅ : (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).Additive := inferInstance
  have h₆ : (projectionIncl (Dq)).Additive := inferInstance
  exact additive_comp_unif _ _ h₂ (additive_comp_unif _ _ h₃ (additive_comp_unif _ _ h₄
    (additive_comp_unif _ _ h₅ h₆)))

attribute [local instance] openedOrbitCut_additive

/-- The tensor comparison of the inclusion into the opening is the identity. -/
theorem inclusion_μ_eq (X Y : P) : Functor.LaxMonoidal.μ (inclusion (centralImage J') F) X Y = 𝟙 _ := by
  unfold readingCutInclusion inclusionMonoidal
  rw [Functor.CoreMonoidal.toMonoidal_toLaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal_μ]
  rfl

/-- The tensor comparison of the inclusion into the opening composes as the identity. -/
theorem inclusion_μ_comp {V W : P} {Z : Opened (centralImage J') F}
    (f : (inclusion (centralImage J') F).obj (V ⊗ W) ⟶ Z) :
    Functor.LaxMonoidal.μ (inclusion (centralImage J') F) V W ≫ f = f := by
  rw [inclusion_μ_eq]
  exact Category.id_comp f

/-- The inverse tensor comparison of the inclusion into the opening composes as the identity. -/
theorem comp_inclusion_δ {V W : P} {Z : Opened (centralImage J') F}
    (f : Z ⟶ (inclusion (centralImage J') F).obj (V ⊗ W)) :
    f ≫ Functor.OplaxMonoidal.δ (inclusion (centralImage J') F) V W = f := by
  have h := Functor.Monoidal.μ_δ (inclusion (centralImage J') F) V W
  have e : Functor.OplaxMonoidal.δ (inclusion (centralImage J') F) V W =
      Functor.LaxMonoidal.μ (inclusion (centralImage J') F) V W ≫
        Functor.OplaxMonoidal.δ (inclusion (centralImage J') F) V W := by
    rw [inclusion_μ_comp]
  rw [e, h]
  exact Category.comp_id f

/-! ## The opened points of a sector at the pointed cut category -/

variable {A : E} {n : ℕ} (b : Module.Basis (Fin n) ℂ (F.obj A))
  (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)

/-- **The opened points of a sector at the pointed cut category** (Section 17): complete orthonormal opened
points of the image of the sector. -/
def sectorCutPoints : OpenedPoints (OCd) ((paletteOrbitCut K passageUnitary N S).obj ((centralImage J').obj A)) n :=
  (sectorPoints K passageUnitary A b hb).map (openedOrbitCut K passageUnitary N S)
    (openedOrbitCut_daggerTensor K passageUnitary N S)

omit [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- The sector state of a vector passes the half-braiding of its sector in the opening, as a whiskered composite. -/
theorem sectorState_passes (x : F.obj A) (W : P) :
    (sectorState (I := centralImage J') A x ▷ (inclusion (centralImage J') F).obj W) ≫
        (inclusion (centralImage J') F).map (centralPassage J' A W).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((inclusion (centralImage J') F).obj W ◁ sectorState (I := centralImage J') A x) := by
  refine (openedSector_passes_central J' (F := F) A x W).trans ?_
  rw [← source_comp, comp_assoc]
  rfl

/-- The sector state of a vector passes the half-braiding of its sector through the comparisons of the inclusion. -/
theorem sectorState_passes_incl (x : F.obj A) (W : P) :
    (sectorState (I := centralImage J') A x ▷ (inclusion (centralImage J') F).obj W) ≫
        Functor.LaxMonoidal.μ (inclusion (centralImage J') F) ((centralImage J').obj A) W ≫
        (inclusion (centralImage J') F).map (centralPassage J' A W).hom ≫
        Functor.OplaxMonoidal.δ (inclusion (centralImage J') F) W ((centralImage J').obj A) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((inclusion (centralImage J') F).obj W ◁ sectorState (I := centralImage J') A x) := by
  rw [inclusion_μ_comp, comp_inclusion_δ]
  exact sectorState_passes x W

/-- **The opened points of a sector at the pointed cut category pass the image of its half-braiding literally.** -/
theorem sectorCutPoints_pass (i : Fin n) (W : P) :
    ((sectorCutPoints K passageUnitary N S b hb).pt i ▷
        (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).obj W) ≫
        Functor.LaxMonoidal.μ (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S)
          ((centralImage J').obj A) W ≫
        (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).map (centralPassage J' A W).hom ≫
        Functor.OplaxMonoidal.δ (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S) W
          ((centralImage J').obj A) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).obj W ◁
        (sectorCutPoints K passageUnitary N S b hb).pt i) :=
  passes_comp_functor (inclusion (centralImage J') F) (openedOrbitCut K passageUnitary N S)
    (sectorState (I := centralImage J') A (b i)) (centralPassage J' A W).hom (sectorState_passes_incl (b i) W)

/-- **Followed by an intertwining map, the opened points of a sector pass the image of the intertwined map**: if
`(ι ▷ W) ≫ c = c_(A,W) ≫ (W ◁ ι)` in the palette, the points `p_i ≫ ι` pass the image of `c` literally. -/
theorem sectorCutPoints_pass_comp {V W : P} (ι : (centralImage J').obj A ⟶ V) (c : V ⊗ W ⟶ W ⊗ V)
    (hι : (ι ▷ W) ≫ c = (centralPassage J' A W).hom ≫ (W ◁ ι)) (i : Fin n) :
    (((sectorCutPoints K passageUnitary N S b hb).pt i ≫
          (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).map ι) ▷
        (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).obj W) ≫
        Functor.LaxMonoidal.μ (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S) V W ≫
        (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).map c ≫
        Functor.OplaxMonoidal.δ (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S) W V =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).obj W ◁
        ((sectorCutPoints K passageUnitary N S b hb).pt i ≫
          (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S).map ι)) :=
  passes_comp_intertwine (inclusion (centralImage J') F ⋙ openedOrbitCut K passageUnitary N S) _ _ ι c hι
    (sectorCutPoints_pass K passageUnitary N S b hb i W)

end SymPlGH.Evaluation.Symmetric
