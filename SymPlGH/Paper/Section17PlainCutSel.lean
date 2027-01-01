module

public import SymPlGH.Paper.Section17PlainCutEdge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtCut

/-!
# Lemmas 17.18, 17.19 and 17.20 in the plain case at a selected orbit

In the plain case of Lemma 17.16(b) (the kernel of the grading of the labels is trivial) the coordinates of
Lemma 17.16 are the points `u` of the even neutral sector read at the pointed cut category of a selected orbit
(`stateCutNeutralPt`), with the coordinate algebra `A` of their product and unit (`coordAlgebra`), of trivial parity,
and the wire `𝒜₀` at a face label `a` of the roster is the range of the fibre of the vacuum pin at `(a, a)`.

* `plainCut_sel_data`: the points are orthonormal, resolve the vacuum pin, and carry the product and the unit of `A`.
* `lemma_17_18_plain_sel`, `lemma_17_19_plain_sel`: Lemmas 17.18 and 17.19 at a selected orbit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PlainCut

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette
  readANorm recordZPointsA PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA
  stateCodeVacuum stateCutReading stateCutPoints stateCutNeutralPt mulReadA PinScales PointsPass)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)

section SelCut


without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Pd

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Wd

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.OCd

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SR

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.u0

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Plr

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "shr" => fun t => (letI := Sel.finiteLabels
  letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
    Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
  rosterShift Sel (τ t))

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)
  {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

without_info_trees
variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

without_info_trees
variable {Ag : Type} [_root_.Group Ag] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ag)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear

without_info_trees
variable (R : GeneratedReading paletteDagger (statePalette Pd Wd)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)
  {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) {t₀ : Fin D}
  (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum Pd Wd) = O.pt t₀) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) (hs₀r : star s₀ = s₀)
  (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA Pd Wd R O t₀)
  (m₀ : A ⊗ A ⟶ A) (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA Pd Wd R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
  (η₀ : 𝟙_ (G.Even T) ⟶ A) (hη : unitReadA Pd Wd R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
  (hC : (cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀))ᴴ *
    cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀) = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • sectorNeutralMulCoord Kf b m₀)
    (colOf (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)) 1)
  (hn : star (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) ⬝ᵥ (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) (hscale : Palette.pzScale Pd * s₀⁻¹ ^ 20 = sN * star sN)


/-! ## The coordinates of the plain case at a selected orbit -/

include squares hb hι hvac hpinP hμ hη in
/-- **The coordinates of the plain case at a selected orbit**: the points of the neutral sector at the cut are
orthonormal, the vacuum pin reads as the projection onto them, and their product and unit are those of the
coordinate algebra in the coordinates `sN x`. -/
theorem plainCut_sel_data
    (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hηP : unitReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA Pd Wd R)
    (hs₀d : s₀ = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ)) (hsN : sN ≠ 0) :
    PointsOrth (SR) (u0) ∧ (SR).G (Palette.stateVacPin Pd Wd) = pointsProj (OCd) (u0) ∧
      (∀ x y, (λ_ (𝟙_ _)).inv ≫ (coordPt (u0) (sN • x) ⊗ₘ coordPt (u0) (sN • y)) ≫
          (SR).pointMul (Palette.stateMulA Pd Wd) = coordPt (u0) (sN • (coordAlgebra laws hn).mul x y)) ∧
      (SR).e₀.inv ≫ (SR).G (Palette.stateUnitA Pd Wd) = coordPt (u0) (sN • (coordAlgebra laws hn).u) := by
  haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  have horth := Palette.stateCut_pointsOrth Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b hb hι
  have hmul := Palette.stateCut_mulCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ
  have hunit := Palette.stateCut_unitCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη
  have hpp : (paletteOrbitCut Kf passageUnitary N Sel).map (paletteDagger.adjoint ιN ≫ ιN) = pointsProj (OCd) (u0) :=
    (sectorNeutralPt_proj Kf passageUnitary N Sel ιN b hb).symm
  have hgrLc := Palette.laxMap_graded_left_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hgrL hpp
    (Palette.stateCut_mulReadA Pd Wd Ssym Kf passageUnitary N Sel R hR)
  have hNmul := Palette.pointsProj_mul_closed horth hgrLc
  have hNunit := Palette.laxMap_unit_fixed_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hηP hpp
    (Palette.stateCut_unitReadA Pd Wd Ssym Kf passageUnitary N Sel R hR)
  refine ⟨horth, ?_, fun x y => ?_, ?_⟩
  · rw [Palette.stateVacPin_read Pd Wd (SR) (SO) (Palette.stateCut_vacuum Pd Wd Ssym Kf passageUnitary N Sel R hR O hvac),
      Palette.stateCut_neutralPt_proj Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hpinP, hs₀d]
  · have e := Palette.prodStates_coordPt horth hmul hNmul (sN • x) (sN • y)
    refine e.trans (congrArg (coordPt (u0)) ?_)
    change sectorNeutralMulCoord Kf b m₀ *ᵥ vecTensor (sN • x) (sN • y) =
      sN • ((sN • sectorNeutralMulCoord Kf b m₀) *ᵥ vecTensor x y)
    rw [vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec,
      smul_smul]
  · have e := Palette.unitReadA_eq_coordPt horth hunit hNunit
    refine e.trans (congrArg (coordPt (u0)) ?_)
    change sectorNeutralUnitCoord Kf b η₀ = sN • (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)
    rw [smul_smul, mul_inv_cancel₀ hsN, one_smul]

/-! ## Lemmas 17.18 and 17.19 at a selected orbit -/

include hb hι hvac hpinP hμ hη laws hn in
/-- **Lemma 17.18 in the plain case at a selected orbit.** At every label `a` of the roster, on the coordinate space
`𝒜₀^a` (the range of the fibre of the vacuum pin at `(a, a)`) with the product and the unit of the strand and the
inner product of the coordinates: (i) the parity is trivial, and it is the coordinates of the passage of the strand
through itself closed on the right by the cup of the strand; (ii)–(iv) as in `AdjointClauses`. -/
theorem lemma_17_18_plain_sel
    (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hηP : unitReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA Pd Wd R)
    (hs₀d : s₀ = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ)) (hsN : sN ≠ 0) (hpass : PointsPass (SR) (u0))
    (hcup : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      CupStandard ((SR).regularFibre (Plr)) (Palette.stateCupA Pd Wd)) (a : OrbitRoster Sel) :
    haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    SymPlGH.Paper.Section17AdjointCut.AdjointClauses ((SR).regularFibre (Plr)) (Palette.stateMulA Pd Wd)
        (Palette.stateUnitA Pd Wd) a (((SR).regularFibre (Plr)).map (Palette.stateVacPin Pd Wd) a a) ∧
      ∀ v : ((SR).regularFibre (Plr)).Idx (.letter (some CompiledLetter.even)) a a → ℂ,
        ((SR).regularFibre (Plr)).map (Palette.stateVacPin Pd Wd) a a *ᵥ v = v →
        ((SR).regularFibre (Plr)).map (SymPlGH.Paper.Section17.closeRight (Palette.stateCupA Pd Wd)
          (Palette.stateLetterCross Pd Wd (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ v = v := by
  haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  obtain ⟨horth, hQ, hprod, hη'⟩ := plainCut_sel_data Ssym Kf passageUnitary N Sel R hR O squares ιN b hb hι hvac
    hpinP m₀ hμ η₀ hη laws hn hgrL hηP hs₀d hsN
  exact adjoint_of_zero_algebra_plain (A := coordAlgebra laws hn) (Plr) (SR) (Palette.stateMulA Pd Wd) (Palette.stateUnitA Pd Wd)
    (Palette.stateVacPin Pd Wd) (Palette.stateLetterCross Pd Wd (some CompiledLetter.even) (some CompiledLetter.even))
    horth hQ hprod hη' hsN (fun i => hpass (some CompiledLetter.even) i) _ hcup a

include hb hι hvac hs₀ hs₀r hpinP hμ hη hC hscale in
/-- **Lemma 17.19 in the plain case at a selected orbit.** The summands of `𝒜₀` (the blocks of the coordinate
algebra) have one dimension `K`; they are matrix algebras (or Clifford summands) of one size, with the inner
product `n Tr(x* y)` and `⟨u, x⟩ = n Tr(x)` on the full matrix algebras into which they split; and the projection
`Π` onto the span of the units of the summands, and the product restricted to its range, are maps of the scalar
calculus, read at every label of the roster. -/
theorem lemma_17_19_plain_sel
    (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hηP : unitReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA Pd Wd R)
    (hs₀d : s₀ = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ)) (hsN : sN ≠ 0) (hpass : PointsPass (SR) (u0)) :
    haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∃ K : ℕ, K ≠ 0 ∧ (∀ l, Zb.k l = K) ∧
    (∃ (μ' B : ℕ) (U : FinSuperStarAlgebra.SuperDiagonalUnits (coordAlgebra laws hn) Zb B), (μ' = 1 ∨ μ' = 2) ∧
      0 < B ∧ (∀ l, Zb.k l = μ' * B ^ 2) ∧
      (μ' = 1 → ∀ l p x, (coordAlgebra laws hn).γ *ᵥ x = -x →
        (coordAlgebra laws hn).mul ((coordAlgebra laws hn).mul (U.y l p) x) (U.y l p) = 0) ∧
      (μ' = 2 → ∃ c : Fin (coordAlgebra laws hn).N → ℂ, (coordAlgebra laws hn).γ *ᵥ c = -c ∧
        (coordAlgebra laws hn).Central c ∧ (coordAlgebra laws hn).mul c c = (coordAlgebra laws hn).u ∧
        (coordAlgebra laws hn).sstar c = c ∧
        ∀ l p x, (coordAlgebra laws hn).γ *ᵥ x = -x → ∃ ν : ℂ,
          (coordAlgebra laws hn).mul ((coordAlgebra laws hn).mul (U.y l p) x) (U.y l p) =
            ν • (coordAlgebra laws hn).mul (U.y l p) c)) ∧
    (∃ (n' : ℕ) (t sz : Fin Zb.r → ℕ)
        (S : ∀ l, Fin (t l) → SymPlGH.Paper.Section17.MatrixSummand (coordAlgebra laws hn) (sz l)),
      (∀ l, sz l = n') ∧ (∀ l, SymPlGH.Paper.Section17.BlockType (Zb.z l) (S l) K) ∧
      (∀ l, ∑ i, (S l i).unit = Zb.z l) ∧ ∑ l, ∑ i, (S l i).unit = (coordAlgebra laws hn).u ∧
      (∀ l i i', (coordAlgebra laws hn).mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger (coordAlgebra laws hn) ((S l i).c *ᵥ matCoords X) =
          (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        FinSuperStarAlgebra.inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) =
          (n' : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        FinSuperStarAlgebra.inner (coordAlgebra laws hn).u ((S l i).c *ᵥ matCoords X) = (n' : ℂ) * X.trace) ∧
    (LinearMap.IsProj (Submodule.span ℂ (Set.range Zb.z)) (Matrix.toLin' (coordAlgebra laws hn).sep) ∧
      (coordAlgebra laws hn).sepᴴ = (coordAlgebra laws hn).sep) ∧
    (∀ a z, ((SR).regularFibre (Plr)).map (SymPlGH.Paper.BlockSizeCalculus.projHat sN (Palette.stateMulA Pd Wd)
        (Palette.stateUnitA Pd Wd) (Palette.stateVacPin Pd Wd)
        (Palette.stateLetterCross Pd Wd (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ
          plainComp (Plr) (SR) (u0) sN z a = plainComp (Plr) (SR) (u0) sN ((coordAlgebra laws hn).sep *ᵥ z) a) ∧
    (∀ a b, a ≠ b → ((SR).regularFibre (Plr)).map (SymPlGH.Paper.BlockSizeCalculus.projHat sN
        (Palette.stateMulA Pd Wd) (Palette.stateUnitA Pd Wd) (Palette.stateVacPin Pd Wd)
        (Palette.stateLetterCross Pd Wd (some CompiledLetter.even) (some CompiledLetter.even))) a b = 0) ∧
    (∀ x y, (coordAlgebra laws hn).sep *ᵥ (coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x)
        ((coordAlgebra laws hn).sep *ᵥ y) =
      (coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x) ((coordAlgebra laws hn).sep *ᵥ y)) ∧
    (∀ a x y, ((SR).regularFibre (Plr)).map (SymPlGH.Paper.BlockSizeCalculus.prodHat sN (Palette.stateMulA Pd Wd)
        (Palette.stateUnitA Pd Wd) (Palette.stateVacPin Pd Wd)
        (Palette.stateLetterCross Pd Wd (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ
        (((SR).regularFibre (Plr)).J _ _ a a *ᵥ relTensorVec a (plainComp (Plr) (SR) (u0) sN x a)
          (plainComp (Plr) (SR) (u0) sN y a)) =
      plainComp (Plr) (SR) (u0) sN ((coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x)
        ((coordAlgebra laws hn).sep *ᵥ y)) a) := by
  haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  obtain ⟨horth, hQ, hprod, hη'⟩ := plainCut_sel_data Ssym Kf passageUnitary N Sel R hR O squares ιN b hb hι hvac
    hpinP m₀ hμ η₀ hη laws hn hgrL hηP hs₀d hsN
  obtain ⟨K, hK0, hK⟩ := Palette.stateCut_blockDim Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hι hvac hs₀ hs₀r
    hpinP m₀ hμ η₀ hη hC laws hn Zb hscale (Palette.crossFlips_of_pass hpass) hsN
  exact ⟨K, hK0, hK, block_size_plain (A := coordAlgebra laws hn) (Plr) (SR) (Palette.stateMulA Pd Wd) (Palette.stateUnitA Pd Wd)
    (Palette.stateVacPin Pd Wd) (Palette.stateLetterCross Pd Wd (some CompiledLetter.even) (some CompiledLetter.even))
    horth hQ hprod hη' hsN (fun i => hpass (some CompiledLetter.even) i) rfl (coordAlgebra_special laws hn) Zb hK⟩

include squares hb hι hμ hη in
/-- The points of the neutral sector at the cut have the coordinates of the product and the unit, and their span is
closed under the read product and contains the read unit. -/
theorem plainCut_sel_closed
    (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hηP : unitReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA Pd Wd R) :
    MulCoords (SR) (u0) (sectorNeutralMulCoord Kf b m₀) ∧ UnitCoords (SR) (u0) (sectorNeutralUnitCoord Kf b η₀) ∧
      (pointsProj (OCd) (u0) ⊗ₘ pointsProj (OCd) (u0)) ≫ mulReadA Pd Wd (SR) ≫ pointsProj (OCd) (u0) =
        (pointsProj (OCd) (u0) ⊗ₘ pointsProj (OCd) (u0)) ≫ mulReadA Pd Wd (SR) ∧
      unitReadA Pd Wd (SR) ≫ pointsProj (OCd) (u0) = unitReadA Pd Wd (SR) := by
  haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  have horth := Palette.stateCut_pointsOrth Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b hb hι
  have hpp : (paletteOrbitCut Kf passageUnitary N Sel).map (paletteDagger.adjoint ιN ≫ ιN) = pointsProj (OCd) (u0) :=
    (sectorNeutralPt_proj Kf passageUnitary N Sel ιN b hb).symm
  refine ⟨Palette.stateCut_mulCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ,
    Palette.stateCut_unitCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη,
    Palette.pointsProj_mul_closed horth (Palette.laxMap_graded_left_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel)
      hgrL hpp (Palette.stateCut_mulReadA Pd Wd Ssym Kf passageUnitary N Sel R hR)),
    Palette.laxMap_unit_fixed_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hηP hpp
      (Palette.stateCut_unitReadA Pd Wd Ssym Kf passageUnitary N Sel R hR)⟩

end SelCut

end SymPlGH.Paper.PlainCut
