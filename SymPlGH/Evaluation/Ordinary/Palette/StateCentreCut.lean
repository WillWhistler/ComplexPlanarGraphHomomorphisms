module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreDiagram
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentreFactors
public import SymPlGH.Evaluation.Symmetric.CodeVacuumPoints
public import SymPlGH.Evaluation.Symmetric.SectorNeutralCut
public import SymPlGH.Algebra.SuperStar.SwapSeparability

/-!
# The centre projection of the strand at the pointed cut category

Lemma 17.19 (`P_Z := m_N c_(N,N) (theta_N ⊗ I) m_N^*`, using the normalization of `N`, and `D^(1/2) m_Z` is
the ordinary COPY on the orthonormal points `eta_i / D^(1/2)`), Lemmas 17.15 and 17.16. Read the
palette with field lines on states at the pointed cut
category of a selected orbit. A read vacuum equal to an opened point stays so at the cut (`stateCut_vacuum`), so the
vacuum pin reads at the cut as the image of the pin of the grade reader at that point (`stateCut_diag_vacPin`), and as
`s₀⁻¹ Π` for the projection `Π` onto the points of a neutral sector `ι` when `ι^* ι = s₀` times that pin
(`stateCut_hpin`). The read product and unit have the fibre caps of the sector as coordinates on these points
(`stateCut_hmul`, `stateCut_hunit`). As properties of the points of the cut reading (`stateCut_pointsOrth`,
`stateCut_pinScales`, `stateCut_mulCoords`, `stateCut_unitCoords`) these give, for the coordinate algebra `A` of the
cut down product and unit, the centre projection at the cut as the sum of the projections onto the normalized block
points (`stateCut_statePZ_eq`), which it fixes (`stateCut_statePZ_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open OpenedPoints (tensorPt)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "Gx" => recordGenMapX P words 0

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

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **A read vacuum equal to an opened point stays so at the pointed cut category.** -/
theorem stateCut_vacuum {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) :
    (stateCutReading P words Kf passageUnitary N Sel R hR).e₀.inv ≫
        (stateCutReading P words Kf passageUnitary N Sel R hR).G (stateCodeVacuum P words) =
      (stateCutPoints P words Kf passageUnitary N Sel R hR O).pt t₀ := by
  unfold stateCutReading stateCutPoints
  exact R.vacuum_comp (paletteOrbitCut Kf passageUnitary N Sel)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_one_ne_zero Kf passageUnitary N Sel) f h) O
    (stateCodeVacuum P words) t₀ hvac

/-- **The reading of a diagram at the cut is the image of its reading in the palette.** -/
theorem stateCut_diag {X Y : Word (PLetter L.period)} (Dg : Diagram (RecordGenX L.period words) X Y) :
    (stateCutReading P words Kf passageUnitary N Sel R hR).diag Gx Dg =
      (paletteOrbitCut Kf passageUnitary N Sel).map (R.diag Gx Dg) :=
  ((stateCutReading P words Kf passageUnitary N Sel R hR).G_read' Gx Dg).symm.trans
    (congrArg (paletteOrbitCut Kf passageUnitary N Sel).map (R.G_read' Gx Dg))

/-- **The vacuum pin at the cut is the image of the pin of the grade reader at the vacuum point.** -/
theorem stateCut_diag_vacPin {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) :
    (stateCutReading P words Kf passageUnitary N Sel R hR).diag Gx vacPinDiag =
      (paletteOrbitCut Kf passageUnitary N Sel).map (statePinA P words R O t₀) :=
  (stateCut_diag P words Ssym Kf passageUnitary N Sel R hR vacPinDiag).trans
    (congrArg (paletteOrbitCut Kf passageUnitary N Sel).map ((diag_vacPin R).trans (congrArg (pin _ _) hvac)))

variable {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)

/-- **The points of the neutral sector at the cut, as points of the strand read at the cut.** -/
def stateCutNeutralPt (k : Fin n) :
    𝟙_ _ ⟶ (stateCutReading P words Kf passageUnitary N Sel R hR).w αA :=
  sectorNeutralPt Kf passageUnitary N Sel ιN b k

include hb in
/-- **The points of the neutral sector at the cut are orthonormal.** -/
theorem stateCutNeutralPt_orth (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) (i j : Fin n) :
    stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b j ≫
        (OCd).adjoint (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b i) =
      if i = j then 𝟙 _ else 0 :=
  sectorNeutralPt_orth Kf passageUnitary N Sel ιN b hb hι i j

include hb in
/-- **The vacuum pin at the cut is `s₀⁻¹` times the projection onto the points of a neutral sector** whose range
projection is `s₀` times the pin of the grade reader at the vacuum point. -/
theorem stateCut_hpin {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {s₀ : ℂ}
    (hs₀ : s₀ ≠ 0) (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA P words R O t₀) :
    (stateCutReading P words Kf passageUnitary N Sel R hR).diag Gx vacPinDiag =
      s₀⁻¹ • pointsProj (OCd) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) := by
  have hp : statePinA P words R O t₀ = s₀⁻¹ • (paletteDagger.adjoint ιN ≫ ιN) := by
    rw [hpinP, smul_smul, inv_mul_cancel₀ hs₀, one_smul]
  exact (stateCut_diag_vacPin P words Ssym Kf passageUnitary N Sel R hR O hvac).trans
    ((congrArg (paletteOrbitCut Kf passageUnitary N Sel).map hp).trans
      (((paletteOrbitCut Kf passageUnitary N Sel).map_smul _ _).trans
        (congrArg (s₀⁻¹ • ·) (sectorNeutralPt_proj Kf passageUnitary N Sel ιN b hb).symm)))

/-- **The read product at the cut has the fibre caps of the sector as coordinates** on the tensor points. -/
theorem stateCut_hmul (m₀ : A ⊗ A ⟶ A)
    (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA P words R ≫ paletteDagger.adjoint ιN =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀) (a c e : Fin n) :
    (stateCutReading P words Kf passageUnitary N Sel R hR).tensorPoint
        (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b a)
        (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b c) ≫
      (stateCutReading P words Kf passageUnitary N Sel R hR).G (stateMulA P words) ≫
        (OCd).adjoint (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b e) =
      sectorNeutralMulCoord Kf b m₀ e (a, c) • 𝟙 _ := by
  exact (Category.assoc _ _ _).trans ((congrArg (tensorPt _ _ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((congrArg (fun z => tensorPt (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b a)
        (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b c) ≫ z ≫
          (OCd).adjoint (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b e))
        (stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR)).trans
      (sectorNeutralPt_mul_coord Kf passageUnitary N Sel ιN b (mulReadA P words R) m₀ hμ e a c)))

/-- **The read unit at the cut has the fibre caps of the sector as coordinates** on the points. -/
theorem stateCut_hunit (η₀ : 𝟙_ (G.Even T) ⟶ A)
    (hη : unitReadA P words R ≫ paletteDagger.adjoint ιN =
      Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀) (e : Fin n) :
    (stateCutReading P words Kf passageUnitary N Sel R hR).e₀.inv ≫
        (stateCutReading P words Kf passageUnitary N Sel R hR).G (stateUnitA P words) ≫
          (OCd).adjoint (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b e) =
      sectorNeutralUnitCoord Kf b η₀ e • 𝟙 _ := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (OCd).adjoint (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b e))
        (stateCut_unitReadA P words Ssym Kf passageUnitary N Sel R hR)).trans
      (sectorNeutralPt_unit_coord Kf passageUnitary N Sel ιN b (unitReadA P words R) η₀ hη e))

/-! ## The points of the neutral sector as points of the cut reading, and the centre projection on them -/

include hb in
/-- **The points of the neutral sector are orthonormal points of the cut reading.** -/
theorem stateCut_pointsOrth (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) :
    PointsOrth (stateCutReading P words Kf passageUnitary N Sel R hR)
      (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) :=
  stateCutNeutralPt_orth P words Ssym Kf passageUnitary N Sel R hR ιN b hb hι

include hb in
/-- **The vacuum pin of the cut reading scales the projection onto the points of the neutral sector.** -/
theorem stateCut_pinScales {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {s₀ : ℂ}
    (hs₀ : s₀ ≠ 0) (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA P words R O t₀) :
    PinScales (stateCutReading P words Kf passageUnitary N Sel R hR)
      (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) s₀⁻¹ :=
  stateCut_hpin P words Ssym Kf passageUnitary N Sel R hR O ιN b hb hvac hs₀ hpinP

/-- **The read product at the cut has the fibre caps of the sector as coordinates.** -/
theorem stateCut_mulCoords (m₀ : A ⊗ A ⟶ A)
    (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA P words R ≫ paletteDagger.adjoint ιN =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀) :
    MulCoords (stateCutReading P words Kf passageUnitary N Sel R hR)
      (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) (sectorNeutralMulCoord Kf b m₀) :=
  stateCut_hmul P words Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ

/-- **The read unit at the cut has the fibre caps of the sector as coordinates.** -/
theorem stateCut_unitCoords (η₀ : 𝟙_ (G.Even T) ⟶ A)
    (hη : unitReadA P words R ≫ paletteDagger.adjoint ιN =
      Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀) :
    UnitCoords (stateCutReading P words Kf passageUnitary N Sel R hR)
      (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) (sectorNeutralUnitCoord Kf b η₀) :=
  stateCut_hunit P words Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη

variable (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) {t₀ : Fin D}
  (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) (hs₀r : star s₀ = s₀)
  (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA P words R O t₀)
  (m₀ : A ⊗ A ⟶ A) (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA P words R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
  (η₀ : 𝟙_ (G.Even T) ⟶ A) (hη : unitReadA P words R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
  (hcross : CrossFlips (stateCutReading P words Kf passageUnitary N Sel R hR)
    (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b))
  (hC : (cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀))ᴴ *
    cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀) = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • sectorNeutralMulCoord Kf b m₀)
    (colOf (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)) 1)
  (hn : star (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) ⬝ᵥ (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk)
  (hscale : pzScale P * s₀⁻¹ ^ 20 = sN * star sN)

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
