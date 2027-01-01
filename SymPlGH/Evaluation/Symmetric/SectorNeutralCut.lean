module

public import SymPlGH.Evaluation.Symmetric.SectorCutCoordinates
public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints

/-!
# A neutral sector of the palette at the pointed cut category

See Lemmas 17.16 and 17.19. Let a palette be opened along
a central functor `J'` with a dagger fibre and read at the pointed cut category, and let `ι` be an isometry from the
central image of a sector `A` into an object `V` carrying a product `μ` and a unit `η`, with
`(ι ⊗ ι) μ ι^* = μ_(J') J'(m₀)` and `η ι^* = ε_(J') J'(η₀)`. For a basis of the fibre of `A` orthonormal for the cap,
the opened points of `A` followed by the image of `ι` (`sectorNeutralPt`) are orthonormal at the cut and resolve the
image of `Π = ι^* ι`; the read product and unit have the fibre caps of `m₀` and `η₀` as coordinates
(`sectorNeutralMulCoord`, `sectorNeutralUnitCoord`). The grading of `μ` by `Π`, the neutrality of `η` and the
coisometry `c ((Π ⊗ Π) μ)^* (Π ⊗ Π) μ = Π` pass to the cut, so the cut down product and unit have a special dagger
Frobenius matrix of coordinates (`sectorNeutral_specialDaggerFrobeniusMatrix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open OpenedPoints (tensorPt)
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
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

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

set_option quotPrecheck false in
local notation "Φc" => (inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)

/-- **The tensor comparison of the inclusion followed by the functor to the pointed cut category is an
isometry.** -/
theorem inclOrbitCut_μ_adjoint_comp (X Y : P) :
    (OCd).adjoint (Functor.LaxMonoidal.μ (Φc) X Y) ≫ Functor.LaxMonoidal.μ (Φc) X Y = 𝟙 _ := by
  have hu := (openedOrbitCut_daggerTensor K passageUnitary N S).μ_unitary
    ((inclusion (centralImage J') F).obj X) ((inclusion (centralImage J') F).obj Y)
  have h1 : Functor.LaxMonoidal.μ (Φc) X Y = Functor.LaxMonoidal.μ (openedOrbitCut K passageUnitary N S)
      ((inclusion (centralImage J') F).obj X) ((inclusion (centralImage J') F).obj Y) :=
    (Functor.LaxMonoidal.comp_μ _ _ _ _).trans
      ((congrArg (Functor.LaxMonoidal.μ (openedOrbitCut K passageUnitary N S) _ _ ≫ ·)
        ((congrArg (openedOrbitCut K passageUnitary N S).map (inclusion_μ_eq (J' := J') (F := F) X Y)).trans
          ((openedOrbitCut K passageUnitary N S).map_id _))).trans (Category.comp_id _))
  exact (congrArg₂ (· ≫ ·) (congrArg (OCd).adjoint h1) h1).trans
    ((congrArg (· ≫ Functor.LaxMonoidal.μ (openedOrbitCut K passageUnitary N S) _ _) hu).trans
      (Iso.inv_hom_id _))

/-- **The unit of the pointed cut category is nonzero**, with the monoidal structures of the cut used here. -/
theorem orbitCut_one_ne_zero :
    𝟙 (𝟙_ (OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point)) ≠ 0 :=
  orbitCut_unit_ne_zero S

/-! ## Points composed with an isometry -/

section Generic

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] (d : MonoidalDagger Q)

/-- **Orthonormal points followed by an isometry are orthonormal.** -/
theorem orth_comp_isometry {X Y : Q} {n : ℕ} (p : Fin n → (𝟙_ Q ⟶ X))
    (hp : ∀ i j, p j ≫ d.adjoint (p i) = if i = j then 𝟙 _ else 0) (f : X ⟶ Y) (hf : f ≫ d.adjoint f = 𝟙 X)
    (i j : Fin n) : (p j ≫ f) ≫ d.adjoint (p i ≫ f) = if i = j then 𝟙 _ else 0 := by
  rw [d.adjoint_comp, Category.assoc, ← Category.assoc f, hf, Category.id_comp, hp]

/-- **Complete points followed by a map resolve its range projection.** -/
theorem sum_comp_adjoint_comp {X Y : Q} {n : ℕ} (p : Fin n → (𝟙_ Q ⟶ X))
    (hc : ∑ k, d.adjoint (p k) ≫ p k = 𝟙 X) (f : X ⟶ Y) :
    ∑ k, d.adjoint (p k ≫ f) ≫ (p k ≫ f) = d.adjoint f ≫ f := by
  have e : ∀ k, d.adjoint (p k ≫ f) ≫ (p k ≫ f) = d.adjoint f ≫ (d.adjoint (p k) ≫ p k) ≫ f := fun k => by
    rw [d.adjoint_comp]
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun k _ => e k, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hc, Category.id_comp]

/-- **A grading of a product by a projection passes along an equality of projections.** -/
theorem graded_of_eq {V : Q} {Pr Pr' : V ⟶ V} (h : Pr = Pr') {μ : V ⊗ V ⟶ V}
    (hgr : (Pr ▷ V) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) : (Pr' ▷ V) ≫ μ ≫ Pr' = (Pr' ⊗ₘ Pr') ≫ μ :=
  h ▸ hgr

/-- **A unit fixed by a projection is fixed by an equal projection.** -/
theorem unit_fixed_of_eq {V : Q} {Pr Pr' : V ⟶ V} (h : Pr = Pr') {η : 𝟙_ Q ⟶ V}
    (hη : η ≫ Pr = η) : η ≫ Pr' = η :=
  h ▸ hη

/-- **A coisometry of a cut down product passes along an equality of projections.** -/
theorem coisometry_of_eq {V : Q} {Pr Pr' : V ⟶ V} (h : Pr = Pr')
    {μ : V ⊗ V ⟶ V} {c : ℂ} (hco : c • (d.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr) :
    c • (d.adjoint ((Pr' ⊗ₘ Pr') ≫ μ) ≫ ((Pr' ⊗ₘ Pr') ≫ μ)) = Pr' :=
  h ▸ hco

end Generic

/-! ## The points of the neutral sector -/

section Points

variable {A : E} {V : P} (ι : (centralImage J').obj A ⟶ V) {n : ℕ} (b : Module.Basis (Fin n) ℂ (F.obj A))
  (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)

/-- **The points of a neutral sector at the pointed cut category**: the opened points of the sector for the basis
`b`, followed by the image of `ι`. -/
def sectorNeutralPt (k : Fin n) :=
  ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
    (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A (b k))) ≫ (Φc).map ι

/-- **The coordinates of a product on the points**: the fibre cap of `m₀` on the basis. -/
def sectorNeutralMulCoord (m₀ : A ⊗ A ⟶ A) : Matrix (Fin n) (Fin n × Fin n) ℂ :=
  fun e p => fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b e))
    (F.map m₀ (Functor.LaxMonoidal.μ F A A (b p.1 ⊗ₜ[ℂ] b p.2)))

/-- **The coordinates of a unit on the points**: the fibre cap of `η₀` on the basis. -/
def sectorNeutralUnitCoord (η₀ : 𝟙_ E ⟶ A) : Fin n → ℂ :=
  fun e => fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b e)) (F.map η₀ (Functor.LaxMonoidal.ε F (1 : ℂ)))

include hb in
/-- **The points of a neutral sector at the cut are orthonormal.** -/
theorem sectorNeutralPt_orth (hι : ι ≫ paletteDagger.adjoint ι = 𝟙 _) (i j : Fin n) :
    sectorNeutralPt K passageUnitary N S ι b j ≫ (OCd).adjoint (sectorNeutralPt K passageUnitary N S ι b i) =
      if i = j then 𝟙 _ else 0 :=
  orth_comp_isometry (OCd) ((sectorPoints K passageUnitary A b hb).map (openedOrbitCut K passageUnitary N S)
      (openedOrbitCut_daggerTensor K passageUnitary N S)).pt
    ((sectorPoints K passageUnitary A b hb).map (openedOrbitCut K passageUnitary N S)
      (openedOrbitCut_daggerTensor K passageUnitary N S)).orth ((Φc).map ι)
    ((congrArg ((Φc).map ι ≫ ·) (inclOrbitCut_map_adjoint K passageUnitary N S ι).symm).trans
      (((Φc).map_comp _ _).symm.trans ((congrArg (Φc).map hι).trans ((Φc).map_id _)))) i j

include hb in
/-- **The points of a neutral sector at the cut resolve the image of the range projection of `ι`.** -/
theorem sectorNeutralPt_proj :
    ∑ k, (OCd).adjoint (sectorNeutralPt K passageUnitary N S ι b k) ≫ sectorNeutralPt K passageUnitary N S ι b k =
      (Φc).map (paletteDagger.adjoint ι ≫ ι) :=
  (sum_comp_adjoint_comp (OCd) ((sectorPoints K passageUnitary A b hb).map (openedOrbitCut K passageUnitary N S)
      (openedOrbitCut_daggerTensor K passageUnitary N S)).pt
    ((sectorPoints K passageUnitary A b hb).map (openedOrbitCut K passageUnitary N S)
      (openedOrbitCut_daggerTensor K passageUnitary N S)).complete ((Φc).map ι)).trans
    ((congrArg (· ≫ (Φc).map ι) (inclOrbitCut_map_adjoint K passageUnitary N S ι).symm).trans
      ((Φc).map_comp _ _).symm)

/-- **The cut product has the fibre caps of `m₀` as coordinates on the points.** -/
theorem sectorNeutralPt_mul_coord (μ : V ⊗ V ⟶ V) (m₀ : A ⊗ A ⟶ A)
    (hμ : (ι ⊗ₘ ι) ≫ μ ≫ paletteDagger.adjoint ι =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀) (e a c : Fin n) :
    tensorPt (sectorNeutralPt K passageUnitary N S ι b a) (sectorNeutralPt K passageUnitary N S ι b c) ≫
        (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ) ≫
        (OCd).adjoint (sectorNeutralPt K passageUnitary N S ι b e) =
      sectorNeutralMulCoord K b m₀ e (a, c) • 𝟙 _ :=
  (congrArg (fun t => tensorPt (sectorNeutralPt K passageUnitary N S ι b a)
      (sectorNeutralPt K passageUnitary N S ι b c) ≫ t) (Category.assoc _ _ _)).trans
    (cutPoints_tensor_coord K passageUnitary N S ι μ m₀ hμ (b a) (b c) (b e))

/-- **The cut unit has the fibre caps of `η₀` as coordinates on the points.** -/
theorem sectorNeutralPt_unit_coord (η : 𝟙_ P ⟶ V) (η₀ : 𝟙_ E ⟶ A)
    (hη : η ≫ paletteDagger.adjoint ι = Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
    (e : Fin n) :
    (Functor.LaxMonoidal.ε (Φc) ≫ (Φc).map η) ≫ (OCd).adjoint (sectorNeutralPt K passageUnitary N S ι b e) =
      sectorNeutralUnitCoord K b η₀ e • 𝟙 _ :=
  (Category.assoc _ _ _).trans (cutPoints_unit_coord K passageUnitary N S ι η η₀ hη (b e))

end Points

/-! ## The laws of the cut down product -/

section Laws

variable {V : P} (Pr : V ⟶ V) (μ : V ⊗ V ⟶ V) (η : 𝟙_ P ⟶ V)

/-- **The grading of a product by a projection passes to the cut.** -/
theorem cut_graded (hgr : (Pr ▷ V) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) :
    ((Φc).map Pr ▷ (Φc).obj V) ≫ (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ) ≫ (Φc).map Pr =
      ((Φc).map Pr ⊗ₘ (Φc).map Pr) ≫ (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ) :=
  (congrArg (((Φc).map Pr ▷ (Φc).obj V) ≫ ·) (Category.assoc _ _ _)).trans
    ((Functor.LaxMonoidal.μ_natural_left_assoc (Φc) Pr V ((Φc).map μ ≫ (Φc).map Pr)).trans
      ((congrArg (Functor.LaxMonoidal.μ (Φc) V V ≫ ·)
        ((congrArg ((Φc).map (Pr ▷ V) ≫ ·) ((Φc).map_comp μ Pr).symm).trans
          (((Φc).map_comp _ _).symm.trans ((congrArg (Φc).map hgr).trans ((Φc).map_comp _ _))))).trans
        (Functor.LaxMonoidal.μ_natural_assoc (Φc) Pr Pr ((Φc).map μ)).symm))

/-- **A unit fixed by a projection stays fixed at the cut.** -/
theorem cut_unit_fixed (hηPr : η ≫ Pr = η) :
    (Functor.LaxMonoidal.ε (Φc) ≫ (Φc).map η) ≫ (Φc).map Pr = Functor.LaxMonoidal.ε (Φc) ≫ (Φc).map η :=
  (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε (Φc) ≫ ·)
    (((Φc).map_comp _ _).symm.trans (congrArg (Φc).map hηPr)))

/-- **A coisometry of the cut down product passes to the cut.** -/
theorem cut_coisometry (c : ℂ)
    (hco : c • (paletteDagger.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr) :
    c • ((OCd).adjoint (((Φc).map Pr ⊗ₘ (Φc).map Pr) ≫ (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ)) ≫
        (((Φc).map Pr ⊗ₘ (Φc).map Pr) ≫ (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ))) = (Φc).map Pr := by
  have hn : ((Φc).map Pr ⊗ₘ (Φc).map Pr) ≫ (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ) =
      Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map ((Pr ⊗ₘ Pr) ≫ μ) :=
    (Functor.LaxMonoidal.μ_natural_assoc (Φc) Pr Pr ((Φc).map μ)).trans
      (congrArg (Functor.LaxMonoidal.μ (Φc) V V ≫ ·) ((Φc).map_comp _ _).symm)
  have hadj : (OCd).adjoint (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map ((Pr ⊗ₘ Pr) ≫ μ)) ≫
      (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map ((Pr ⊗ₘ Pr) ≫ μ)) =
      (Φc).map (paletteDagger.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) :=
    (congrArg (· ≫ (Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map ((Pr ⊗ₘ Pr) ≫ μ)))
      (((OCd).adjoint_comp _ _).trans
        (congrArg (· ≫ (OCd).adjoint (Functor.LaxMonoidal.μ (Φc) V V))
          (inclOrbitCut_map_adjoint K passageUnitary N S _).symm))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((Φc).map (paletteDagger.adjoint ((Pr ⊗ₘ Pr) ≫ μ)) ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (Φc).map ((Pr ⊗ₘ Pr) ≫ μ))
              (inclOrbitCut_μ_adjoint_comp K passageUnitary N S V V)).trans (Category.id_comp _)))).trans
          ((Φc).map_comp _ _).symm))
  exact (congrArg (fun t => c • ((OCd).adjoint t ≫ t)) hn).trans
    ((congrArg (c • ·) hadj).trans (((Φc).map_smul c _).symm.trans (congrArg (Φc).map hco)))

end Laws

/-! ## The coordinate algebra of the neutral sector -/

section Algebra

variable {A : E} {V : P} (ι : (centralImage J').obj A ⟶ V) {n : ℕ} (b : Module.Basis (Fin n) ℂ (F.obj A))
  (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (μ : V ⊗ V ⟶ V) (η : 𝟙_ P ⟶ V)

include hb in
/-- **The coordinates of the cut down product and unit of a neutral sector form a special dagger Frobenius matrix
algebra** (Lemma 17.19): for an isometric `ι` carrying `μ` and `η` to the images of `m₀` and `η₀`, with `Π = ι^* ι`
grading `μ`, fixing `η` and making `c ((Π ⊗ Π) μ)^* (Π ⊗ Π) μ = Π`, and `|s|² = c`, the coordinates `s M₀` and
`s⁻¹ e₀` of `s (Π ⊗ Π) μ` and `s⁻¹ η` at the cut, where the cut product `μc` and unit `ηc` (the images of `μ` and
`η` through the comparisons) are associative, unital and Frobenius. -/
theorem sectorNeutral_specialDaggerFrobeniusMatrix (h1 : 𝟙 (𝟙_ (OrbitCut (completedProjectionNorm N) S.dagger
      S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point)) ≠ 0)
    (hι : ι ≫ paletteDagger.adjoint ι = 𝟙 _)
    (m₀ : A ⊗ A ⟶ A) (η₀ : 𝟙_ E ⟶ A)
    (hμ : (ι ⊗ₘ ι) ≫ μ ≫ paletteDagger.adjoint ι =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
    (hη : η ≫ paletteDagger.adjoint ι = Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
    (hgr : ((paletteDagger.adjoint ι ≫ ι) ▷ V) ≫ μ ≫ (paletteDagger.adjoint ι ≫ ι) =
      ((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ)
    (hηP : η ≫ (paletteDagger.adjoint ι ≫ ι) = η) {c : ℂ}
    (hco : c • (paletteDagger.adjoint (((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ) ≫
      (((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ)) = paletteDagger.adjoint ι ≫ ι)
    {s : ℂ} (hs : s ≠ 0) (hsc : s * star s = c)
    (μc : (Φc).obj V ⊗ (Φc).obj V ⟶ (Φc).obj V) (hμc : μc = Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ)
    (ηc : 𝟙_ _ ⟶ (Φc).obj V) (hηc : ηc = Functor.LaxMonoidal.ε (Φc) ≫ (Φc).map η)
    (hassoc : (μc ▷ (Φc).obj V) ≫ μc = (α_ _ _ _).hom ≫ ((Φc).obj V ◁ μc) ≫ μc)
    (hunitL : (ηc ▷ (Φc).obj V) ≫ μc = (λ_ _).hom) (hunitR : ((Φc).obj V ◁ ηc) ≫ μc = (ρ_ _).hom)
    (hfrob : ((Φc).obj V ◁ (OCd).adjoint μc) ≫ (α_ _ _ _).inv ≫ (μc ▷ (Φc).obj V) = μc ≫ (OCd).adjoint μc) :
    SpecialDaggerFrobeniusMatrix (s • sectorNeutralMulCoord K b m₀) (colOf (s⁻¹ • sectorNeutralUnitCoord K b η₀))
      1 := by
  subst hμc hηc
  exact neutral_specialDaggerFrobeniusMatrix (d := OCd) (u := sectorNeutralPt K passageUnitary N S ι b)
    (μ := Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ) (η := Functor.LaxMonoidal.ε (Φc) ≫ (Φc).map η)
    (P := (Φc).map (paletteDagger.adjoint ι ≫ ι)) (s := s) (M₀ := sectorNeutralMulCoord K b m₀)
    (e₀ := sectorNeutralUnitCoord K b η₀) h1
    (sectorNeutralPt_orth K passageUnitary N S ι b hb hι) (sectorNeutralPt_proj K passageUnitary N S ι b hb)
    hassoc hunitL hunitR hfrob (cut_graded K passageUnitary N S _ μ hgr) (cut_unit_fixed K passageUnitary N S _ η hηP)
    hs (cut_coisometry K passageUnitary N S _ μ (s * star s) (hsc.symm ▸ hco))
    (fun e a c' => sectorNeutralPt_mul_coord K passageUnitary N S ι b μ m₀ hμ e a c')
    (fun e => sectorNeutralPt_unit_coord K passageUnitary N S ι b η η₀ hη e)

include hb in
/-- **The coordinates of the cut down product and unit of a neutral sector form a special dagger Frobenius matrix
algebra**, for the product and unit read through the comparisons of the functor from the palette to the pointed cut
category (`sectorNeutral_specialDaggerFrobeniusMatrix`; that functor is the inclusion into the opening followed by the
functor from the opening). -/
theorem sectorNeutral_specialDaggerFrobeniusMatrix_of_cut (hι : ι ≫ paletteDagger.adjoint ι = 𝟙 _)
    (m₀ : A ⊗ A ⟶ A) (η₀ : 𝟙_ E ⟶ A)
    (hμ : (ι ⊗ₘ ι) ≫ μ ≫ paletteDagger.adjoint ι =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
    (hη : η ≫ paletteDagger.adjoint ι = Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
    (hgr : ((paletteDagger.adjoint ι ≫ ι) ▷ V) ≫ μ ≫ (paletteDagger.adjoint ι ≫ ι) =
      ((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ)
    (hηP : η ≫ (paletteDagger.adjoint ι ≫ ι) = η) {c : ℂ}
    (hco : c • (paletteDagger.adjoint (((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ) ≫
      (((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ)) = paletteDagger.adjoint ι ≫ ι)
    {s : ℂ} (hs : s ≠ 0) (hsc : s * star s = c)
    (μc : (paletteOrbitCut K passageUnitary N S).obj V ⊗ (paletteOrbitCut K passageUnitary N S).obj V ⟶
      (paletteOrbitCut K passageUnitary N S).obj V)
    (hμc : μc = Functor.LaxMonoidal.μ (paletteOrbitCut K passageUnitary N S) V V ≫
      (paletteOrbitCut K passageUnitary N S).map μ)
    (ηc : 𝟙_ _ ⟶ (paletteOrbitCut K passageUnitary N S).obj V)
    (hηc : ηc = Functor.LaxMonoidal.ε (paletteOrbitCut K passageUnitary N S) ≫
      (paletteOrbitCut K passageUnitary N S).map η)
    (hassoc : (μc ▷ (paletteOrbitCut K passageUnitary N S).obj V) ≫ μc =
      (α_ _ _ _).hom ≫ ((paletteOrbitCut K passageUnitary N S).obj V ◁ μc) ≫ μc)
    (hunitL : (ηc ▷ (paletteOrbitCut K passageUnitary N S).obj V) ≫ μc = (λ_ _).hom)
    (hunitR : ((paletteOrbitCut K passageUnitary N S).obj V ◁ ηc) ≫ μc = (ρ_ _).hom)
    (hfrob : ((paletteOrbitCut K passageUnitary N S).obj V ◁ (OCd).adjoint μc) ≫ (α_ _ _ _).inv ≫
      (μc ▷ (paletteOrbitCut K passageUnitary N S).obj V) = μc ≫ (OCd).adjoint μc) :
    SpecialDaggerFrobeniusMatrix (s • sectorNeutralMulCoord K b m₀) (colOf (s⁻¹ • sectorNeutralUnitCoord K b η₀))
      1 :=
  sectorNeutral_specialDaggerFrobeniusMatrix K passageUnitary N S ι b hb μ η
    (orbitCut_one_ne_zero K passageUnitary N S) hι m₀ η₀ hμ hη hgr hηP hco hs hsc μc hμc ηc hηc hassoc hunitL
    hunitR hfrob

end Algebra

end SymPlGH.Evaluation.Symmetric
