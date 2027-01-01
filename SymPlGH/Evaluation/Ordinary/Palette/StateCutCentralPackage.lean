module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutSuperPackage
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Symmetric.OrbitCutCentralSuperPoints
public import SymPlGH.Evaluation.Symmetric.ReadingCutHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ReadingCompPass
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentreFactors

/-!
# Central super points at the fermionic cut from a half-braided sector of the palette

Lemma 17.16 (`N^+ = 1^(+m)` and `N^- = f^(+m')` in `Z(C_2)`),
Lemma 17.19. Let `ι₀ : V → A` be an isometry of a
transparent half-braided palette object into the read strand, intertwining its half-braiding with the read crossings
of the strand, whose range projection absorbs either factor of the read product and fixes the read unit, with the
special law of scale `c`. At the pointed cut category, let the image of `V` be resolved by the unit and a cut fermion,
with its points and its arrows from a braided cut fermion spanned by central ones, and let the restrictions of the
read product and unit to the image be central. Then the read strand has super points resolving the range projection of
the image of `ι₀`, passing the read crossings of the strand literally (even points) and with the braiding of the
fermion (odd points), whose rescaled coordinates `√c M`, `e/√c` form a special dagger Frobenius matrix algebra with a
unit of squared norm the dimension, when the read COPY cup is standard at the cut (`stateCut_centralSuperPackage`).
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
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **A restricted product carried by a lax monoidal functor**: when `(ι ⊗ ι) m₀ ι' = g`, `m = μ (Φ m₀)` and
`a = Φ ι'`, then `(Φ ι ⊗ Φ ι) m a = μ (Φ g)`. -/
theorem image_restrict_mul {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
    (Φ : C ⥤ D) [Φ.LaxMonoidal] {V A : C} (ι : V ⟶ A) (ι' : A ⟶ V) (m₀ : A ⊗ A ⟶ A) {g : V ⊗ V ⟶ V}
    (hs : (ι ⊗ₘ ι) ≫ m₀ ≫ ι' = g) {m : Φ.obj A ⊗ Φ.obj A ⟶ Φ.obj A}
    (hm : m = Functor.LaxMonoidal.μ Φ A A ≫ Φ.map m₀) {a : Φ.obj A ⟶ Φ.obj V} (ha : a = Φ.map ι') :
    (Φ.map ι ⊗ₘ Φ.map ι) ≫ m ≫ a = Functor.LaxMonoidal.μ Φ V V ≫ Φ.map g := by
  subst hm ha hs
  rw [Functor.map_comp, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Category.assoc]

/-- **A restricted unit carried by a lax monoidal functor**: when `u₀ ι' = g`, `u = ε (Φ u₀)` and `a = Φ ι'`, then
`u a = ε (Φ g)`. -/
theorem image_restrict_unit {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
    (Φ : C ⥤ D) [Φ.LaxMonoidal] {V A : C} (ι' : A ⟶ V) (u₀ : 𝟙_ C ⟶ A) {g : 𝟙_ C ⟶ V}
    (hs : u₀ ≫ ι' = g) {u : 𝟙_ D ⟶ Φ.obj A} (hu : u = Functor.LaxMonoidal.ε Φ ≫ Φ.map u₀)
    {a : Φ.obj A ⟶ Φ.obj V} (ha : a = Φ.map ι') :
    u ≫ a = Functor.LaxMonoidal.ε Φ ≫ Φ.map g := by
  subst hu ha hs
  rw [Functor.map_comp, Category.assoc]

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

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)

set_option quotPrecheck false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

set_option quotPrecheck false in
local notation "OCt" => OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N Sel R hR

set_option quotPrecheck false in
local notation "Rc" => paletteCutReading Kf passageUnitary N Sel R hR

set_option quotPrecheck false in
local notation "pOC" => paletteOrbitCut Kf passageUnitary N Sel

variable {V : Pc} (ι₀ : V ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  (hl : ((paletteDagger.adjoint ι₀ ≫ ι₀) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ι₀ ≫ ι₀) =
    ((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ mulReadA P words R)
  (hr : (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ι₀ ≫ ι₀) =
    ((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ mulReadA P words R)
  (hη : unitReadA P words R ≫ paletteDagger.adjoint ι₀ ≫ ι₀ = unitReadA P words R)

/-- **The image at the cut of a sector of the read strand**, as an arrow into the read strand at the cut. -/
abbrev stateCutSector : (pOC).obj V ⟶ (SRK).w αA := (pOC).map ι₀

variable (b : HalfBraiding V) (t : ∀ A, (centralPassage J' A V).inv = (b.β ((centralImage J').obj A)).hom)

set_option quotPrecheck false in
local notation "bN" => readingCutHB Kf passageUnitary N Sel b t

/-- **The image of an isometry is an isometry at the cut.** -/
theorem stateCut_image_isometry (hι₀ : ι₀ ≫ paletteDagger.adjoint ι₀ = 𝟙 V) :
    (pOC).map ι₀ ≫ (OCd).adjoint ((pOC).map ι₀) = 𝟙 _ :=
  have h := (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint ι₀
  (congrArg ((pOC).map ι₀ ≫ ·) h).symm.trans (((pOC).map_comp ι₀ (paletteDagger.adjoint ι₀)).symm.trans
    ((congrArg (pOC).map hι₀).trans ((pOC).map_id V)))

include hl in
/-- **The image of a sector absorbs the read product of two of its arrows at the cut.** -/
theorem stateCut_image_mul_absorb (hι₀ : ι₀ ≫ paletteDagger.adjoint ι₀ = 𝟙 V) :
    ((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ mulReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀ =
      ((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ mulReadA P words (SRK) :=
  have hg := stateCut_sector_graded_left P words Ssym Kf passageUnitary N Sel R hR ι₀ hl
  have hi := stateCut_image_isometry P words Ssym Kf passageUnitary N Sel R ι₀ hι₀
  have hp : (pOC).map ι₀ ≫ (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀ = (pOC).map ι₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pOC).map ι₀) hi).trans (Category.id_comp _))
  have e₁ : ((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) =
      ((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ▷ (SRK).w αA) :=
    (congrArg₂ (· ⊗ₘ ·) hp.symm (Category.comp_id ((pOC).map ι₀)).symm).trans
      ((tensorHom_comp_tensorHom _ _ _ _).symm.trans
        (congrArg (((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ ·) (tensorHom_id _ _)))
  have e₂ : ((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫
      (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) =
      ((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) :=
    (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) hp hp)
  (congrArg (· ≫ mulReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ ·) hg).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ mulReadA P words (SRK)) e₂))))

/-- **The image of a sector intertwines the carried half-braiding with the read crossings at the cut**, when the
sector intertwines the half-braiding with the read crossings of the palette. -/
theorem stateCut_image_pass (y : PLetter L.period)
    (hpass : (ι₀ ▷ R.w (.letter y)) ≫ (R.e αA (.letter y)).inv ≫
        R.G (stateLetterCross P words (some CompiledLetter.even) y) ≫ (R.e (.letter y) αA).hom =
      (b.β (R.w (.letter y))).hom ≫ (R.w (.letter y) ◁ ι₀)) :
    ((pOC).map ι₀ ▷ (SRK).w (.letter y)) ≫ (((SRK).e αA (.letter y)).inv ≫
        (SRK).G (stateLetterCross P words (some CompiledLetter.even) y) ≫ ((SRK).e (.letter y) αA).hom) =
      ((bN).β ((SRK).w (.letter y))).hom ≫ ((SRK).w (.letter y) ◁ (pOC).map ι₀) := by
  have h := GeneratedReading.comp_passes R (pOC) hpass
    (readingCutHB_image Kf passageUnitary N Sel b t (R.w (.letter y)))
  exact h

include hl hr hη in
/-- **Central super points at the fermionic cut from a half-braided sector of the palette, with their passages and
laws** (Lemmas 17.16 and 17.19). -/
theorem stateCut_centralSuperPackage (c : ℕ) (hc : 0 < c)
    (hco₀ : (c : ℂ) • (paletteDagger.adjoint (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R) ≫ (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R)) = paletteDagger.adjoint ι₀ ≫ ι₀)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion Sel squares)
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre Sel squares (SRK)) (stateCupA P words))
    (hι₀ : ι₀ ≫ paletteDagger.adjoint ι₀ = 𝟙 V)
    (hbu : ∀ U, paletteDagger.adjoint (b.β U).hom = (b.β U).inv)
    (hpass : ∀ y : PLetter L.period, (ι₀ ▷ R.w (.letter y)) ≫ (R.e αA (.letter y)).inv ≫
        R.G (stateLetterCross P words (some CompiledLetter.even) y) ≫ (R.e (.letter y) αA).hom =
      (b.β (R.w (.letter y))).hom ≫ (R.w (.letter y) ◁ ι₀))
    (rO : ∀ cf' : CutFermion Sel squares, cf'.obj = cf.obj →
      FiniteResolution (fun s : Bool => if s then cf'.obj else 𝟙_ (OCt)) ((pOC).obj V))
    (hspanU : ∃ (n : ℕ) (u : Fin n → (𝟙_ (OCt) ⟶ (pOC).obj V)), (∀ l, CentralHom unitHB (bN) (u l)) ∧
      ∀ x : 𝟙_ (OCt) ⟶ (pOC).obj V, ∃ w : Fin n → (𝟙_ (OCt) ⟶ 𝟙_ (OCt)), x = ∑ l, w l ≫ u l)
    (hspanV : ∃ (cf' : CutFermion Sel squares) (_ : cf'.obj = cf.obj)
      (B : FermionBraiding (OCd) cf'.obj cf'.square) (n : ℕ) (v : Fin n → (cf'.obj ⟶ (pOC).obj V)),
      (∀ l, CentralHom B.toHalfBraiding (bN) (v l)) ∧
      ∀ y : cf'.obj ⟶ (pOC).obj V, ∃ w : Fin n → (cf'.obj ⟶ cf'.obj), y = ∑ l, w l ≫ v l)
    (hμ : CentralHom (tensorHB (bN) (bN)) (bN)
      (((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ mulReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀)))
    (hηc : CentralHom unitHB (bN) (unitReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀))) :
    ∃ (cf' : CutFermion Sel squares) (_ : cf'.obj = cf.obj) (B : FermionBraiding (OCd) cf'.obj cf'.square)
      (m m' : ℕ) (U : Fin m → (𝟙_ (OCt) ⟶ (SRK).w αA)) (Vo : Fin m' → (cf'.obj ⟶ (SRK).w αA))
      (Mc : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints (OCd) cf'.square ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) U Vo (mulReadA P words (SRK))
        (unitReadA P words (SRK)) Mc e ∧
      PointsPass (SRK) U ∧
      (∀ (y : PLetter L.period) (j : Fin m'), (SRK).OddPointPasses B.toHalfBraiding (Vo j)
        ((SRK).G (stateLetterCross P words (some CompiledLetter.even) y))) ∧
      (∀ g : (SRK).w αA ⟶ (SRK).w αA, CentralHom (bN) (bN)
          (stateCutSector P words Ssym Kf passageUnitary N Sel R hR ι₀ ≫ g ≫
            (OCd).adjoint (stateCutSector P words Ssym Kf passageUnitary N Sel R hR ι₀)) →
        ∀ i k, ∃ t : ℂ, U i ≫ g ≫ (OCd).adjoint (U k) = t • 𝟙 _) ∧
      (∀ g : (SRK).w αA ⟶ (SRK).w αA, CentralHom (bN) (bN)
          (stateCutSector P words Ssym Kf passageUnitary N Sel R hR ι₀ ≫ g ≫
            (OCd).adjoint (stateCutSector P words Ssym Kf passageUnitary N Sel R hR ι₀)) →
        ∀ j l, ∃ t : ℂ, Vo j ≫ g ≫ (OCd).adjoint (Vo l) = t • 𝟙 cf'.obj) ∧
      ∃ (n : ℕ) (eqv : Fin m ⊕ Fin m' ≃ Fin n),
        SpecialDaggerFrobeniusMatrix (coordMul eqv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) Mc)
          (colOf (coordUnit eqv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e)) 1 ∧
        star (coordUnit eqv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e) ⬝ᵥ
          coordUnit eqv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e = n := by
  obtain ⟨cf', hobj, B, hsV⟩ := hspanV
  have hbN := readingCutHB_unitary Kf passageUnitary N Sel b t hbu
  have hι := stateCut_image_isometry P words Ssym Kf passageUnitary N Sel R ι₀ hι₀
  have hmul := stateCut_image_mul_absorb P words Ssym Kf passageUnitary N Sel R hR ι₀ hl hι₀
  have hunit := stateCut_sector_unit_absorb P words Ssym Kf passageUnitary N Sel R hR ι₀ hη
  have hcs := exists_cutCentralSuperPoints Sel squares cf' B hbN (rO cf' hobj) hspanU hsV ((pOC).map ι₀) hι
    (mulReadA P words (SRK)) (unitReadA P words (SRK)) hmul hunit hμ hηc
  obtain ⟨m, m', U, Vo, Mc, e, hP, hU, hV, hcU, hcV⟩ := hcs
  have hpI := fun y => stateCut_image_pass P words Ssym Kf passageUnitary N Sel R hR ι₀ b t y (hpass y)
  have hstd' : Ordinary.CupStandard (orbitCutRegularFibre Sel squares (Rc)) (stateCupA P words) := hstd
  have hPs : SuperPoints (OCd) cf'.square (stateCutRangeProj P words Ssym Kf passageUnitary N Sel R hR ι₀) U Vo
      (mulReadA P words (Rc)) (unitReadA P words (Rc)) Mc e := hP
  have hlaws := stateCut_superLaws P words Ssym Kf passageUnitary N Sel R hR ι₀ hl hr hη c hc hco₀ squares cf'
    (B.leftFermion cf'.move) hstd' hPs
  exact ⟨cf', hobj, B, m, m', U, Vo, Mc, e, hP, fun y i => hU i _ _ (hpI y), fun y j => hV j _ _ (hpI y), hcU, hcV,
    m + m', finSumFinEquiv, hlaws⟩

/-- **The read product restricted along the image of a sector is central at the pointed cut category** when its
restriction in the palette is a central product Lemma 17.16: from `(ι₀ ⊗ ι₀) μ ι₀† = g` with `g` central for
the tensor square of `b` and `b`, the image product commutes with the tensor square of `readingCutHB` and itself. -/
theorem stateCut_image_mul_central {g : V ⊗ V ⟶ V} (hpal : CentralHom (tensorHB b b) b g)
    (hs : (ι₀ ⊗ₘ ι₀) ≫ mulReadA P words R ≫ paletteDagger.adjoint ι₀ = g) :
    CentralHom (tensorHB (bN) (bN)) (bN)
      (((pOC).map ι₀ ⊗ₘ (pOC).map ι₀) ≫ mulReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀)) := by
  have hc := readingCutHB_mul_central Kf passageUnitary N Sel b t hpal
  have hr := stateCut_mulReadA (P := P) (words := words) (Ssym := Ssym) (Kf := Kf)
    (passageUnitary := passageUnitary) (N := N) (Sel := Sel) (R := R) (hR := hR)
  have ha := (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint ι₀
  have e := image_restrict_mul (pOC) ι₀ (paletteDagger.adjoint ι₀) (mulReadA P words R) hs hr ha.symm
  exact (congrArg (CentralHom (tensorHB (bN) (bN)) (bN)) e).mpr hc

/-- **The read unit followed by the adjoint image of a sector is central at the pointed cut category** when its
restriction in the palette is a central unit: from `η ι₀† = g` with `g` central from the half-braiding of the unit to
`b`, the image commutes with the half-braiding of the unit and `readingCutHB`. -/
theorem stateCut_image_unit_central {g : 𝟙_ Pc ⟶ V} (hpal : CentralHom unitHB b g)
    (hs : unitReadA P words R ≫ paletteDagger.adjoint ι₀ = g) :
    CentralHom unitHB (bN) (unitReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀)) := by
  have hc := readingCutHB_unit_central Kf passageUnitary N Sel b t hpal
  have hr := stateCut_unitReadA (P := P) (words := words) (Ssym := Ssym) (Kf := Kf)
    (passageUnitary := passageUnitary) (N := N) (Sel := Sel) (R := R) (hR := hR)
  have ha := (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint ι₀
  have e := image_restrict_unit (pOC) (paletteDagger.adjoint ι₀) (unitReadA P words R) hs hr ha.symm
  exact (congrArg (CentralHom unitHB (bN)) e).mpr hc

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
