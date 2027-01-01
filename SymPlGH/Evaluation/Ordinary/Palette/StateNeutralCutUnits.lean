module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCentre

/-!
# The matrix units of the neutral algebra at the pointed cut category

Lemma 17.19 (all `D_i` are one number `D`), Lemma 17.27 (matrix factors are taken in orthonormal homogeneous
matrix units with one scale per corner, by the left and right star actions). A lax monoidal functor
carries a product graded by a projection on either side, and a unit
fixed by it, to the images (`laxMap_graded_left`, `laxMap_graded_right`, `laxMap_unit_fixed`); a neutral grade absorbs
the second factor of a graded product as it absorbs the first (`neutral_absorb_right_of_graded`).

At the pointed cut category of a selected orbit, the points of a neutral sector whose range projection grades the read
product of the strand on both sides and fixes its unit, with the coordinates of a special dagger Frobenius matrix
algebra whose blocks have one dimension `D`, give matrix units of the blocks of the neutral algebra as states of the
strand read at the cut, of the size `√D` (`stateCut_stateMatrixUnits`). For the palette with the extras the neutral pin
grades the read product on both sides and fixes the unit, so the blocks of the coordinate algebra of the neutral part,
of one dimension by `stateNeutralCut_blockDim`, give such matrix units (`stateNeutralCut_stateMatrixUnits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-! ## Graded products through a lax monoidal functor -/

section Lax

variable {C₁ C₂ : Type*} {c₁ : Category C₁} {m₁ : MonoidalCategory C₁} {c₂ : Category C₂}
  {m₂ : MonoidalCategory C₂} (F : C₁ ⥤ C₂) {hF : F.LaxMonoidal} {V : C₁} (Pr : V ⟶ V) (μ : V ⊗ V ⟶ V)
  (η : 𝟙_ C₁ ⟶ V)

/-- **A product graded by a projection on the left stays so through a lax monoidal functor**, every structure of the
two categories found by unification. -/
theorem laxMap_graded_left (hgr : (Pr ▷ V) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) :
    (F.map Pr ▷ F.obj V) ≫ (Functor.LaxMonoidal.μ F V V ≫ F.map μ) ≫ F.map Pr =
      (F.map Pr ⊗ₘ F.map Pr) ≫ (Functor.LaxMonoidal.μ F V V ≫ F.map μ) := by
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp, ← F.map_comp, hgr, F.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc]

/-- **A product graded by a projection on the right stays so through a lax monoidal functor.** -/
theorem laxMap_graded_right (hgr : (V ◁ Pr) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) :
    (F.obj V ◁ F.map Pr) ≫ (Functor.LaxMonoidal.μ F V V ≫ F.map μ) ≫ F.map Pr =
      (F.map Pr ⊗ₘ F.map Pr) ≫ (Functor.LaxMonoidal.μ F V V ≫ F.map μ) := by
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← F.map_comp, hgr, F.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc]

/-- **A unit fixed by a projection stays fixed through a lax monoidal functor.** -/
theorem laxMap_unit_fixed (hη : η ≫ Pr = η) :
    (Functor.LaxMonoidal.ε F ≫ F.map η) ≫ F.map Pr = Functor.LaxMonoidal.ε F ≫ F.map η := by
  rw [Category.assoc, ← F.map_comp, hη]

variable {F Pr μ η}

/-- `laxMap_graded_left` for a projection and a product equal to the images. -/
theorem laxMap_graded_left_of_eq {Pr' : F.obj V ⟶ F.obj V} {μ' : F.obj V ⊗ F.obj V ⟶ F.obj V}
    (hgr : (Pr ▷ V) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) (hP : F.map Pr = Pr')
    (hμ : μ' = Functor.LaxMonoidal.μ F V V ≫ F.map μ) : (Pr' ▷ F.obj V) ≫ μ' ≫ Pr' = (Pr' ⊗ₘ Pr') ≫ μ' := by
  subst hP hμ
  exact laxMap_graded_left F Pr μ hgr

/-- `laxMap_graded_right` for a projection and a product equal to the images. -/
theorem laxMap_graded_right_of_eq {Pr' : F.obj V ⟶ F.obj V} {μ' : F.obj V ⊗ F.obj V ⟶ F.obj V}
    (hgr : (V ◁ Pr) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) (hP : F.map Pr = Pr')
    (hμ : μ' = Functor.LaxMonoidal.μ F V V ≫ F.map μ) : (F.obj V ◁ Pr') ≫ μ' ≫ Pr' = (Pr' ⊗ₘ Pr') ≫ μ' := by
  subst hP hμ
  exact laxMap_graded_right F Pr μ hgr

/-- `laxMap_unit_fixed` for a projection and a unit equal to the images. -/
theorem laxMap_unit_fixed_of_eq {Pr' : F.obj V ⟶ F.obj V} {η' : 𝟙_ C₂ ⟶ F.obj V} (hη : η ≫ Pr = η)
    (hP : F.map Pr = Pr') (hη' : η' = Functor.LaxMonoidal.ε F ≫ F.map η) : η' ≫ Pr' = η' := by
  subst hP hη'
  exact laxMap_unit_fixed F Pr η hη

end Lax

/-! ## The neutral grade absorbs the second factor -/

section Neutral

variable {Q : Type*} [Category Q] [Preadditive Q] [MonoidalCategory Q] [MonoidalPreadditive Q] {V : Q}
  (μ : V ⊗ V ⟶ V)

/-- **The neutral grade absorbs the second factor into the output**: for projectors grading a product with a neutral
index `t₀` on the right, orthogonal and resolving the identity, `(1 ⊗ P_(t₀)) μ P_(t₀) = (P_(t₀) ⊗ P_(t₀)) μ`. -/
theorem neutral_absorb_right_of_graded {D : ℕ} (Pg : Fin D → (V ⟶ V)) (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D)
    (hgr : ∀ a b, (Pg a ⊗ₘ Pg b) ≫ μ ≫ Pg (mulIdx a b) = (Pg a ⊗ₘ Pg b) ≫ μ)
    (hone : ∀ a, mulIdx a t₀ = a) (horth : ∀ a b, a ≠ b → Pg a ≫ Pg b = 0) (htot : ∑ t, Pg t = 𝟙 V) :
    (V ◁ Pg t₀) ≫ μ ≫ Pg t₀ = (Pg t₀ ⊗ₘ Pg t₀) ≫ μ := by
  have hg : ∀ t, (Pg t ⊗ₘ Pg t₀) ≫ μ ≫ Pg t = (Pg t ⊗ₘ Pg t₀) ≫ μ := fun t => by
    have h := hgr t t₀
    rwa [hone] at h
  have hsplit : V ◁ Pg t₀ = ∑ t, Pg t ⊗ₘ Pg t₀ := by rw [← id_tensorHom, ← htot, sum_tensor]
  rw [hsplit, Preadditive.sum_comp, Finset.sum_eq_single t₀ (fun t _ ht => ?_)
    (fun h => absurd (Finset.mem_univ t₀) h)]
  · exact hg t₀
  · rw [← Category.assoc, ← hg t, Category.assoc, Category.assoc, horth t t₀ ht, Limits.comp_zero,
      Limits.comp_zero]

/-- **A product graded by a projection on the right is graded by an equal projection.** -/
theorem graded_right_of_eq {Pr Pr' : V ⟶ V} (h : Pr = Pr')
    (hgr : (V ◁ Pr) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) : (V ◁ Pr') ≫ μ ≫ Pr' = (Pr' ⊗ₘ Pr') ≫ μ :=
  h ▸ hgr

end Neutral

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The matrix units at the pointed cut category of a selected orbit -/

section SelCut

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear
attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)

set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR

variable {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _)
  (m₀ : A ⊗ A ⟶ A) (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA P words R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
  (η₀ : 𝟙_ (G.Even T) ⟶ A) (hη : unitReadA P words R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
  (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
    ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA P words R)
  (hgrR : (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ (paletteDagger.adjoint ιN ≫ ιN)) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
    ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA P words R)
  (hηP : unitReadA P words R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA P words R)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • sectorNeutralMulCoord Kf b m₀)
    (colOf (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)) 1)
  (hn : star (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) ⬝ᵥ (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) = n)

include hb hι hμ hη hgrL hgrR hηP in
/-- **The neutral algebra at the cut has matrix units of its blocks, all of one size, as states of the strand**
(Section 17): for points of a neutral sector whose range projection grades the read product on both sides
and fixes the read unit, when the blocks of the coordinate algebra have one dimension `D`, matrix units of size `√D`,
the diagonal units of a block summing to its block state, all `s` times states of the span with coordinates `c`. -/
theorem stateCut_stateMatrixUnits (hsN : star sN = sN) (hsN0 : sN ≠ 0) (Zb : (coordAlgebra laws hn).EvenBlocks)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) :
    ∃ (c : Fin Zb.r → Fin (Nat.sqrt Dk) → Fin (Nat.sqrt Dk) → Fin n → ℂ)
      (f : Fin Zb.r → Fin (Nat.sqrt Dk) → Fin (Nat.sqrt Dk) → (𝟙_ _ ⟶ (SR).w αA)),
      StateMatrixUnits P words (SR) f ∧ (∀ l, Zb.k l = Nat.sqrt Dk ^ 2) ∧
        (∀ l, ∑ p, f l p p =
          centreBlockState (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) laws hn Zb l) ∧
        (∀ l p q, f l p q = sN • coordPt (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) (c l p q)) ∧
        ∀ l p q, ∃ x, f l p q = coordPt (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) x := by
  have hpp : (paletteOrbitCut Kf passageUnitary N Sel).map (paletteDagger.adjoint ιN ≫ ιN) =
      pointsProj (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
        Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point)
        (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) :=
    (sectorNeutralPt_proj Kf passageUnitary N Sel ιN b hb).symm
  refine stateMatrixUnits_of_blocks (stateCut_pointsOrth P words Ssym Kf passageUnitary N Sel R hR ιN b hb hι)
    ?_ ?_ (stateCut_mulCoords P words Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ)
    (stateCut_unitCoords P words Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη) ?_ laws hn hsN hsN0 Zb hk
  · have h := laxMap_graded_left_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hgrL hpp
      (stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR)
    exact h
  · have h := laxMap_graded_right_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hgrR hpp
      (stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR)
    exact h
  · have h := laxMap_unit_fixed_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hηP hpp
      (stateCut_unitReadA P words Ssym Kf passageUnitary N Sel R hR)
    exact h

end SelCut

/-! ## The matrix units at the pointed cut category of the palette with the extras -/

section Link

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)
  (hC : cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
    (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1)
  (Zb : (coordAlgebra (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary
    τ hτ N S hr hlabel hsa htw b hb)
    (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)).EvenBlocks)

include hr hlabel in
/-- **The neutral pin absorbs the second factor of the read product into its output**:
`(1 ⊗ P̂₀) μ P̂₀ = (P̂₀ ⊗ P̂₀) μ` for the scaled pin `P̂₀` of the grade reader at the neutral point. -/
theorem stateNeutralPin_graded_right :
    ((statePaletteReading P words Kc hG char D₁).w αA ◁
        ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK)
          (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)))) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK)
          (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))) =
      (((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK) (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)))
          ⊗ₘ ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK) (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))))
        ≫ mulReadA P words (statePaletteReading P words Kc hG char D₁) :=
  neutral_absorb_right_of_graded (mulReadA P words (statePaletteReading P words Kc hG char D₁))
    (fun t => (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) t)
    (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel))
    (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))
    (statePalette_gradedMulR P words Kc hG char D₁ G hK hr hlabel)
    (gradeIdxMul_one_right (tagGrade_bijective P words Kc hG char G hlabel))
    (statePalette_pinA_orth P words Kc hG char D₁ hK G hr hlabel)
    (statePalette_pinA_total P words Kc hG char D₁ hK G hr hlabel)

set_option maxHeartbeats 610000 in
include hlabel hb hC in
/-- **The neutral algebra at the cut of the palette with the extras has matrix units of its blocks, all of one size,
as states of the strand** (Section 17): when the blocks of the coordinate algebra of the neutral
part have one dimension `D` (`stateNeutralCut_blockDim`), matrix units of size `√D`, and `D` is the square of the
size; the diagonal units of a block sum to its block state (`centreBlockState`), and every unit is `√s` times the state
with coordinates `c` of the span of the points of the neutral sector. -/
theorem stateNeutralCut_stateMatrixUnits {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) :
    ∃ (c : Fin Zb.r → Fin (Nat.sqrt Dk) → Fin (Nat.sqrt Dk) → Fin n → ℂ)
      (f : Fin Zb.r → Fin (Nat.sqrt Dk) → Fin (Nat.sqrt Dk) →
        (𝟙_ _ ⟶ (stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
          (statePaletteReading_unitDetects P words Kc hG char D₁)).w αA)),
      StateMatrixUnits P words (stateCutReading P words Kf passageUnitary N S
        (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)) f ∧
        (∀ l, Zb.k l = Nat.sqrt Dk ^ 2) ∧
        (∀ l, ∑ p, f l p p = centreBlockState (stateCutNeutralPt P words Ssym Kf passageUnitary N S
            (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)
            (stateNeutralι D₁ τ hsa htw) b)
          (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
            hr hlabel hsa htw b hb)
          (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
            hr hlabel hsa htw b hb hC) Zb l) ∧
        (∀ l p q, f l p q = (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) • coordPt (stateCutNeutralPt P words Ssym Kf
          passageUnitary N S (statePaletteReading P words Kc hG char D₁)
          (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b) (c l p q)) ∧
        ∀ l p q, ∃ x, f l p q = coordPt (stateCutNeutralPt P words Ssym Kf passageUnitary N S
          (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)
          (stateNeutralι D₁ τ hsa htw) b) x := by
  have hpin := stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
    (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)
  have hgrL := graded_of_eq hpin.symm (stateNeutralPin_graded P words Kc hG char D₁ G hK hr hlabel)
  have hgrR := graded_right_of_eq _ hpin.symm
    (stateNeutralPin_graded_right P words Kc hG char D₁ G hK hr hlabel)
  have hηP := unit_fixed_of_eq hpin.symm (statePalette_unitNeutral P words Kc hG char D₁ G hK hr hlabel)
  have hsr : star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) = (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  exact stateCut_stateMatrixUnits P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
    (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b hb
    (stateNeutralι_comp_adjoint D₁ τ hτ hsa htw) (stateNeutralEvenMul hsa htw)
    (stateNeutralι_mulReadA D₁ τ hτ hsa htw) (stateNeutralEvenUnit hsa htw)
    (stateNeutralι_unitReadA D₁ τ hτ hsa htw) hgrL hgrR hηP
    (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb)
    (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)
    hsr (sqrt_card_grades_ne_zero (G := G)) Zb hk

end Link

end SymPlGH.Evaluation.Ordinary.Palette
