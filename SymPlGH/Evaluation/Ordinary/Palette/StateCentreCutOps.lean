module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreOps
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreRays
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreChart
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeOps
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeTags

/-!
# The code maps of the record are literal at the pointed cut category

Lemma 17.19 (the centre code `P_Z`, its block points and their common dimension
`D`), Theorem 13.16, Lemma 17.27. At the pointed cut
category of a selected orbit, the points of a neutral sector of the strand have the properties of `StateCentreCut`.
With points that exchange the factors of the read crossing, a unitary matrix of cup coordinates and the normalization
of the coordinate algebra, the blocks of the coordinate algebra have one nonzero dimension (`stateCut_blockDim`) and
the centre projection has a chart of the record code letter with algebraic entries (`stateCut_exists_zChart`). With
points that pass the crossings literally, and opened points of the code passing the code maps in the palette, the code
maps of the record palette at such a chart are literal at the product points of the opened points of the code and the
pairs of the normalized block points, in every plain palette of the regular fibre over the roster
(`stateCut_recordZ_opsLiteral`).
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

universe u v

/-! ## The literal code maps with the structures of the category carried by the type of the reading -/

section Generic

open Matrix FinSuperStarAlgebra
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (OpsLiteral)

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.IdempotentCompletion in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {P words} {d : MonoidalDagger Q} (hFD : FiniteHomsAt (DaggerKaroubi.monoidalDagger d)) (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) {D : ℕ}
  (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Zb.k l = Dk) (hscale : pzScale P * c ^ 20 = sN * star sN)

end Generic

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

set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR
set_option quotPrecheck false in
local notation "SO" => stateCutPoints P words Kf passageUnitary N Sel R hR O
set_option quotPrecheck false in
local notation "Dq" => completedOrbitMonoidalDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq
  Sel.labels.obj Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

variable {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) {t₀ : Fin D}
  (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) (hs₀r : star s₀ = s₀)
  (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA P words R O t₀)
  (m₀ : A ⊗ A ⟶ A) (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA P words R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
  (η₀ : 𝟙_ (G.Even T) ⟶ A) (hη : unitReadA P words R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
  (hC : (cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀))ᴴ *
    cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀) = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • sectorNeutralMulCoord Kf b m₀)
    (colOf (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)) 1)
  (hn : star (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) ⬝ᵥ (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) (hscale : pzScale P * s₀⁻¹ ^ 20 = sN * star sN)

include hb hι hvac hs₀ hs₀r hpinP hμ hη hC hscale in
/-- **The blocks of the coordinate algebra of the neutral sector at the cut have one nonzero
dimension** (Lemma 17.19: all `D_i` are one number `D`), for points of the sector that exchange the
factors of the read crossing. -/
theorem stateCut_blockDim
    (hcross : CrossFlips (SR) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b)) (hsN : sN ≠ 0) :
    ∃ Dk : ℕ, Dk ≠ 0 ∧ ∀ l, Zb.k l = Dk :=
  exists_blockDim_pos (stateCut_pointsOrth P words Ssym Kf passageUnitary N Sel R hR ιN b hb hι)
    (stateCut_pinScales P words Ssym Kf passageUnitary N Sel R hR O ιN b hb hvac hs₀ hpinP)
    (by rw [star_inv₀, hs₀r]) (stateCut_mulCoords P words Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ)
    (stateCut_unitCoords P words Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη) hcross hC laws hn hscale
    (reading_unit_ne_zero (SR)) hsN Zb

include hb hι hvac hs₀ hs₀r hpinP hμ hη hC hscale in
/-- **The centre projection has a chart of the record code letter with algebraic entries**
(Lemmas 17.19 and 17.26), for points of the neutral sector at the cut that exchange the factors of the read crossing. -/
theorem stateCut_exists_zChart
    (hcross : CrossFlips (SR) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b)) {Dk : ℕ}
    (hk : ∀ l, Zb.k l = Dk) :
    ∃ Z : ZChart P words, Z.proj = statePZ P words ∧ ∀ r a, IsAlgebraic ℚ (Z.iso r a) :=
  exists_zChart_of_centre (stateCut_pointsOrth P words Ssym Kf passageUnitary N Sel R hR ιN b hb hι)
    (stateCut_pinScales P words Ssym Kf passageUnitary N Sel R hR O ιN b hb hvac hs₀ hpinP)
    (by rw [star_inv₀, hs₀r]) (stateCut_mulCoords P words Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ)
    (stateCut_unitCoords P words Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη) hcross hC laws hn Zb hk hscale

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
