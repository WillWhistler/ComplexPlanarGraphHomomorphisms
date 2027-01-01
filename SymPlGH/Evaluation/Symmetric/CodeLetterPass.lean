module

public import SymPlGH.Evaluation.Symmetric.OpenedSectorPoints
public import SymPlGH.Evaluation.Symmetric.CodeComponentPass
public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtensionAdjoint

/-!
# The opened points of the code pass every range with the extras

See Theorem 13.16 and Section 17. Let an extension of the first opening of
the code by extras make the code sector central in the ranges with the extras through the half-braiding `extBraid`
of the code sector, as the extension by extras passed by every sector does (`extensionOfPassing_codePassage`). In
the extended opening the opened points of a range identified with the code range are sector states of the points of
the fibre followed by the code iso and the identification (`codePoints₂_pt_eq`), and a sector state passes the
half-braiding of its sector past every range with the extras literally (`sectorPoint_passes`, from
`openedSector_passes_central`). The code iso intertwines that half-braiding with the half-braiding of the code
range, which passes the extras (`extCodePassAlong_natural`, from `extCenterMap`); so along a unitary identification
`v` of the code range with a range `Z` with the extras, the opened points of `Z` (`Extension.codePoints₂`) pass the
half-braiding of the code range carried along `v` (`extCodePassAlong`) past every range with the extras
(`codePoints₂_extPass`). For a reading of an alphabet with a code letter whose passage of the code past a word `Y`
reads as that half-braiding, the opened points pass the reading of the passage literally in the extended opening
(`readingToOpened₂_wordPass`), hence in the component with the extras (`readingToComponent₂_wordPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix

universe u v

section Passes

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]

/-- **A literal passage is carried along an intertwiner**: if `p` passes `c` literally and
`(u ▷ Y) ≫ c' = c ≫ (Y ◁ u)`, then `p ≫ u` passes `c'` literally. -/
theorem passes_comp_natural {K K' Y : Q} (p : 𝟙_ Q ⟶ K) (u : K ⟶ K') (c : K ⊗ Y ⟶ Y ⊗ K)
    (c' : K' ⊗ Y ⟶ Y ⊗ K') (hp : (p ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p))
    (hu : (u ▷ Y) ≫ c' = c ≫ (Y ◁ u)) :
    ((p ≫ u) ▷ Y) ≫ c' = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ (p ≫ u)) := by
  rw [comp_whiskerRight, Category.assoc, hu, reassoc_of% hp, MonoidalCategory.whiskerLeft_comp]

end Passes

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {E : Word Unit → Word Unit → Type}
  {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **The half-braiding of the code range carried along `v`**, past a range with the extras: for a code range
passing the extras and a unitary identification `v` of it with a range `Z` with the extras,
`(v⁻¹ ▷ W) ≫ c_(K,W) ≫ (W ◁ v)`. -/
def extCodePassAlong (hY : PassesExtras (Φ := Φ) (E := E) (t := t) (codeRange Φ Kin))
    {Z : ExtRanges (extendAlphabet F₁ E t)} (v : (rangeInclusion E t Φ).obj (codeRange Φ Kin) ≅ Z)
    (W : ExtRanges (extendAlphabet F₁ E t)) : Z ⊗ W ⟶ W ⊗ Z :=
  (v.inv ▷ W) ≫ (extBraid hY W).hom ≫ (W ◁ v.hom)

namespace CodeOpeningData

open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {K : CodeOpeningData Φ Kin} (X : K.Extension)
  (hcode : PassesExtras (Φ := Φ) (E := X.E) (t := X.t) ((centralImage K.J).obj K.code))
  (hX : ∀ W : X.Ambient, (centralPassage X.J' K.code W).hom =
    (X.τ.hom.app K.code ▷ W) ≫ (extBraid hcode W).hom ≫ (W ◁ X.τ.inv.app K.code))
  (hY : PassesExtras (Φ := Φ) (E := X.E) (t := X.t) (codeRange Φ Kin))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  CompactOpening.inclusionMonoidal
  Extension.openedMonoidal₂ Extension.mapOMonoidal

namespace Extension

/-- **The sector state of a point of the fibre of the code** in the extended opening. -/
abbrev sectorPoint (a : K.Point) :
    𝟙_ X.Opened₂ ⟶ (show X.Opened₂ from (centralImage X.J').obj K.code) :=
  of (I := centralImage X.J') K.code (ρ_ ((centralImage X.J').obj K.code)).hom (K.point a)

set_option maxHeartbeats 800000 in
/-- **The sector state passes the half-braiding of the code sector** past every range with the extras, literally
in the extended opening Theorem 13.16. -/
theorem sectorPoint_passes (a : K.Point) (W : X.Ambient) :
    (X.sectorPoint a ▷ (ι₂ X).obj W) ≫ (ι₂ X).map (centralPassage X.J' K.code W).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((ι₂ X).obj W ◁ X.sectorPoint a) := by
  refine (openedSector_passes_central X.J' (F := K.fib) K.code (K.point a) W).trans ?_
  rw [← source_comp, comp_assoc]
  rfl

include hX in
/-- **The code iso intertwines the half-braidings of the code sector and of the code range** with the extras. -/
theorem extCodePassAlong_natural {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z)
    (W : X.Ambient) :
    ((X.τ.hom.app K.code ≫ (rangeInclusion X.E X.t Φ).map K.codeIso.hom ≫ v.hom) ▷ W) ≫
        extCodePassAlong hY v W =
      (centralPassage X.J' K.code W).hom ≫
        (W ◁ (X.τ.hom.app K.code ≫ (rangeInclusion X.E X.t Φ).map K.codeIso.hom ≫ v.hom)) := by
  have hc : ((rangeInclusion X.E X.t Φ).map K.codeIso.hom ▷ W) ≫ (extBraid hY W).hom =
      (extBraid hcode W).hom ≫ (W ◁ (rangeInclusion X.E X.t Φ).map K.codeIso.hom) :=
    (extCenterMap hcode hY K.codeIso.hom).comm W
  rw [hX]
  simp only [extCodePassAlong, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp_assoc W (X.τ.inv.app K.code) (X.τ.hom.app K.code),
    Iso.inv_hom_id_app, MonoidalCategory.whiskerLeft_id, Category.id_comp]

set_option maxHeartbeats 800000 in
/-- **The opened points of a range identified with the code range are sector states** followed by the comparison
of the central images, the code iso and the identification: the change of ambient carries the coefficient of the
opened point to that of the sector state (`mapCoefficient_rightUnitor`). -/
theorem codePoints₂_pt_eq {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z)
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv) (i : Fin (Fintype.card K.Point)) :
    (X.codePoints₂ v hv).pt i =
      X.sectorPoint ((Fintype.equivFin K.Point).symm i) ≫
        (ι₂ X).map (X.τ.hom.app K.code ≫ (rangeInclusion X.E X.t Φ).map K.codeIso.hom ≫ v.hom) := by
  change comp (comp (source (I := centralImage X.J') (F := K.fib)
        (Functor.LaxMonoidal.ε (rangeInclusion X.E X.t Φ)))
      (mapHom (rangeInclusion X.E X.t Φ) X.τ
        (comp (of (I := centralImage K.J) K.code (ρ_ _).hom (K.point ((Fintype.equivFin K.Point).symm i)))
          (source K.codeIso.hom)))) (source v.hom) =
    comp (of (I := centralImage X.J') K.code (ρ_ ((centralImage X.J').obj K.code)).hom
        (K.point ((Fintype.equivFin K.Point).symm i)))
      (source (X.τ.hom.app K.code ≫ (rangeInclusion X.E X.t Φ).map K.codeIso.hom ≫ v.hom))
  simp only [comp_of_source, mapHom_of, comp_source_of]
  congr 1
  rw [mapCoefficient_rightUnitor]
  simp only [Category.assoc]

include hX in
set_option maxHeartbeats 2300000 in
/-- **The opened points of a range identified with the code range pass every range with the extras** in the
extended opening (Theorem 17.5): the passage is the half-braiding of the code range carried
along the identification. -/
theorem codePoints₂_extPass {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z)
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv)
    (i : Fin (Fintype.card K.Point)) (W : X.Ambient) :
    ((X.codePoints₂ v hv).pt i ▷ (ι₂ X).obj W) ≫ (ι₂ X).map (extCodePassAlong hY v W) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((ι₂ X).obj W ◁ (X.codePoints₂ v hv).pt i) := by
  rw [X.codePoints₂_pt_eq v hv i]
  refine passes_comp_natural (X.sectorPoint ((Fintype.equivFin K.Point).symm i))
    ((ι₂ X).map (X.τ.hom.app K.code ≫ (rangeInclusion X.E X.t Φ).map K.codeIso.hom ≫ v.hom))
    ((ι₂ X).map (centralPassage X.J' K.code W).hom) ((ι₂ X).map (extCodePassAlong hY v W))
    (X.sectorPoint_passes _ W) ?_
  have h := congrArg (ι₂ X).map (X.extCodePassAlong_natural hcode hX hY v W)
  rw [Functor.map_comp, Functor.map_comp, ι₂_whiskerRight, ι₂_whiskerLeft] at h
  exact h

include hX in
set_option maxHeartbeats 2700000 in
/-- **The opened points pass the reading of the passage of the code past a word literally in the extended
opening** (Theorem 17.5 and Section 17), for a reading in the ranges with the extras whose passage of the code past
the word is the half-braiding of the code range carried along `v`. -/
theorem readingToOpened₂_wordPass (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {ι' : Type}
    {A : Alphabet (Option ι')} (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A)
    (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv) (Y : Word (Option ι'))
    (g : A.homSpan (.tensor (.letter none) Y) (.tensor Y (.letter none)))
    (hg : (R.e (.letter none) Y).inv ≫ R.G g ≫ (R.e Y (.letter none)).hom = extCodePassAlong hY v (R.w Y))
    (i : Fin (Fintype.card K.Point)) :
    ((X.codePoints₂ v hv).pt i ▷ (X.readingToOpened₂ D₁ c R).w Y) ≫
        ((X.readingToOpened₂ D₁ c R).e (.letter none) Y).inv ≫ (X.readingToOpened₂ D₁ c R).G g ≫
          ((X.readingToOpened₂ D₁ c R).e Y (.letter none)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((X.readingToOpened₂ D₁ c R).w Y ◁ (X.codePoints₂ v hv).pt i) := by
  have key : ((X.readingToOpened₂ D₁ c R).e (.letter none) Y).inv ≫
      (X.readingToOpened₂ D₁ c R).G g ≫ ((X.readingToOpened₂ D₁ c R).e Y (.letter none)).hom =
        (Functor.Monoidal.μIso (ι₂ X) (R.w (.letter none)) (R.w Y)).hom ≫
          (ι₂ X).map (extCodePassAlong hY v (R.w Y)) ≫
            (Functor.Monoidal.μIso (ι₂ X) (R.w Y) (R.w (.letter none))).inv := by
    change ((Functor.Monoidal.μIso (ι₂ X) (R.w (.letter none)) (R.w Y)).hom ≫
        (ι₂ X).map (R.e (.letter none) Y).inv) ≫ (ι₂ X).map (R.G g) ≫
        ((ι₂ X).map (R.e Y (.letter none)).hom ≫
          (Functor.Monoidal.μIso (ι₂ X) (R.w Y) (R.w (.letter none))).inv) = _
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc (ι₂ X) (R.G g) (R.e Y (.letter none)).hom,
      ← Functor.map_comp_assoc (ι₂ X) (R.e (.letter none) Y).inv, hg]
  exact (congrArg (fun x => ((X.codePoints₂ v hv).pt i ▷ (ι₂ X).obj (R.w Y)) ≫ x) key).trans
    ((congrArg (fun x => ((X.codePoints₂ v hv).pt i ▷ (ι₂ X).obj (R.w Y)) ≫ x)
      (X.ι₂_conj (extCodePassAlong hY v (R.w Y)))).trans
      (X.codePoints₂_extPass hcode hX hY v hv i (R.w Y)))

end Extension

variable (E t)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := E) (t := t) ((centralImage K.J).obj A))

variable (K) in
/-- **The half-braiding of the code sector in the extension by extras passed by every sector** is the
half-braiding `extBraid` of the code sector. -/
theorem extensionOfPassing_codePassage (W : (K.extensionOfPassing E t hG).Ambient) :
    (centralPassage (K.extensionOfPassing E t hG).J' K.code W).hom =
      ((K.extensionOfPassing E t hG).τ.hom.app K.code ▷ W) ≫
        (extBraid (hG K.code : PassesExtras (Φ := Φ) (E := (K.extensionOfPassing E t hG).E)
          (t := (K.extensionOfPassing E t hG).t) ((centralImage K.J).obj K.code)) W).hom ≫
        (W ◁ (K.extensionOfPassing E t hG).τ.inv.app K.code) := by
  change _ = (𝟙 _ ▷ W) ≫ _ ≫ (W ◁ 𝟙 _)
  rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (Category.comp_id _).symm

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
