module

public import SymPlGH.Evaluation.Symmetric.CodeCopyPass
public import SymPlGH.Evaluation.Symmetric.CodeMonodromy
public import SymPlGH.Evaluation.Symmetric.ZeroGradeReading
public import SymPlGH.Evaluation.Structural.OpenedVacuum
public import SymPlGH.Evaluation.Structural.OpenedFusionReadings
public import SymPlGH.Evaluation.Structural.OpenedCopy

/-!
# The vacuum of the code at the opened points, and the label of the neutral grade

Theorem 13.16
(`√d ρ(e₀ ⊗ η) = η`). The opened point of the code range at the vacuum label is the vacuum point
of the code range (`codeRangePoints_vac`, from `openedPoint_vac` and the realization of the vacuum). Along a unitary
identification `v` of the code range with a range with the extras, the opened point at the vacuum label is the
vacuum point carried along `v` (`extCodePointAlong`, `Extension.codePoints₂_vac`). For a reading in the ranges with
the extras whose vacuum of the code letter reads as that point, the read vacuum is the opened point at the vacuum
label in the extended opening (`Extension.readingToOpened₂_vacuum`) and in the component with the extras
(`readingToComponent₂_vacuum`); a read vacuum equal to an opened point stays so along a reading followed by a
functor (`GeneratedReading.vacuum_comp`).

On a unit component the strand unit `η` is fixed by the grade projector of the neutral grade, and the grade
projector at the vacuum label is `√d ρ(e₀ ⊗ ·)`, which scales `η` by `√d / √d'` when `√d' ρ(e₀ ⊗ η) = η`
(`vacuum_scaled`). The grade projectors of distinct grades are orthogonal and `η† η` is the rank of the strand, so
the vacuum label is the label of the neutral grade (`OpenedGrades.label_one_eq_vac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix

universe u v u' v'

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
variable {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {ι : Type} {F : Alphabet (Option ι)}
  (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
  (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
  (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
  (faithful : ∀ {X Y : Word (Option ι)} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0)

/-- **A read vacuum equal to an opened point stays so** along a reading followed by a functor: if
`e₀⁻¹ G(vac) = p_j`, then the same holds for the reading followed by the functor at the image point. -/
theorem vacuum_comp {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (vac : F.homSpan .empty (.letter none))
    (j : Fin D) (hvac : R.e₀.inv ≫ R.G vac = O.pt j) :
    (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).e₀.inv ≫
        (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).G vac =
      (Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt j) := by
  change ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map R.e₀.inv) ≫ Φ.map (R.G vac) = _
  rw [Category.assoc, ← Φ.map_comp, hvac]

end GeneratedReading

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {E : Word Unit → Word Unit → Type}
  {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **The vacuum point of the code range carried along `v`**, a point of a range with the extras. -/
def extCodePointAlong {Z : ExtRanges (extendAlphabet F₁ E t)}
    (v : (rangeInclusion E t Φ).obj (codeRange Φ Kin) ≅ Z) : 𝟙_ (ExtRanges (extendAlphabet F₁ E t)) ⟶ Z :=
  (Functor.Monoidal.εIso (rangeInclusion E t Φ)).hom ≫ (rangeInclusion E t Φ).map (pointRange Φ Kin) ≫ v.hom

namespace CodeOpeningData

open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal

/-- **The opened point of the code range at the vacuum label is the vacuum point of the code range** (Theorem 13.16):
the opened point at the vacuum label is the trivial-sector representative of the vacuum map of the code sector,
which the code iso carries to the vacuum point. -/
theorem codeRangePoints_vac :
    K.codeRangePoints.pt (Fintype.equivFin K.Point K.vac) =
      (inclusion (centralImage K.J) K.fib).map (pointRange Φ Kin) := by
  change comp (K.openedPoint ((Fintype.equivFin K.Point).symm (Fintype.equivFin K.Point K.vac)))
      (source (I := centralImage K.J) (F := K.fib) K.codeIso.hom) =
    source (I := centralImage K.J) (F := K.fib) (pointRange Φ Kin)
  rw [Equiv.symm_apply_apply, K.openedPoint_vac, source_comp, K.point_real]

namespace Extension

variable {K} (X : K.Extension)

attribute [local instance] CompactOpening.inclusionMonoidal

set_option maxHeartbeats 300000 in
/-- **The opened point at the vacuum label of a range identified with the code range** is the vacuum point of the
code range carried along the identification. -/
theorem codePoints₂_vac {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z)
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv) :
    (X.codePoints₂ v hv).pt (Fintype.equivFin K.Point K.vac) = (ι₂ X).map (extCodePointAlong v) := by
  rw [X.codePoints₂_pt_mapOf v hv]
  have hp : X.mapO.map (K.codeRangePoints.pt (Fintype.equivFin K.Point K.vac)) =
      (ι₂ X).map ((rangeInclusion X.E X.t Φ).map (pointRange Φ Kin)) :=
    (congrArg X.mapO.map K.codeRangePoints_vac).trans
      (mapHom_source (rangeInclusion X.E X.t Φ) X.τ (pointRange Φ Kin))
  have he : (ι₂ X).map (Functor.Monoidal.εIso (rangeInclusion X.E X.t Φ)).hom =
      (Functor.Monoidal.εIso X.mapO).hom := rfl
  rw [hp, ← he, extCodePointAlong, Functor.map_comp, Functor.map_comp]
  exact Category.assoc _ _ _

set_option maxHeartbeats 400000 in
/-- **The read vacuum is the opened point at the vacuum label in the extended opening**
(Theorem 13.16 and Lemma 17.16), for
a reading in the ranges with the extras whose vacuum of the code letter reads as the vacuum point of the code range
carried along `v`. -/
theorem readingToOpened₂_vacuum (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {ι' : Type}
    {A : Alphabet (Option ι')} (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A)
    (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv)
    (vac : A.homSpan .empty (.letter none)) (hg : R.G vac = R.e₀.hom ≫ extCodePointAlong v) :
    (X.readingToOpened₂ D₁ c R).e₀.inv ≫ (X.readingToOpened₂ D₁ c R).G vac =
      (X.codePoints₂ v hv).pt (Fintype.equivFin K.Point K.vac) := by
  rw [X.codePoints₂_vac v hv]
  change ((Functor.Monoidal.εIso (ι₂ X)).hom ≫ (ι₂ X).map R.e₀.inv) ≫ (ι₂ X).map (R.G vac) = _
  rw [Category.assoc, ← Functor.map_comp, hg, Iso.inv_hom_id_assoc, X.ι₂_εIso_comp]

end Extension

section Component

variable {K} (χ : K.ComponentDatum)

attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal

set_option maxHeartbeats 400000 in
/-- **The read vacuum at the opened point of the vacuum label passes to the component with the extras.** -/
theorem readingToComponent₂_vacuum (D₁ : LetterDuals F₁) {ι' : Type} {A : Alphabet (Option ι')}
    (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)) A)
    (v : (rangeInclusion χ.ext.E χ.ext.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)).adjoint v.hom = v.inv)
    (vac : A.homSpan .empty (.letter none))
    (hvac : (χ.ext.readingToOpened₂ D₁ χ.char R).e₀.inv ≫ (χ.ext.readingToOpened₂ D₁ χ.char R).G vac =
      (χ.ext.codePoints₂ v hv).pt (Fintype.equivFin K.Point K.vac)) :
    (readingToComponent₂ χ D₁ R).e₀.inv ≫ (readingToComponent₂ χ D₁ R).G vac =
      (componentCodePoints χ v hv).pt (Fintype.equivFin K.Point K.vac) := by
  unfold readingToComponent₂ componentCodePoints
  exact (χ.ext.readingToOpened₂ D₁ χ.char R).vacuum_comp (toComponent₂ χ)
    (toComponent₂_daggerTensor χ).map_adjoint (toComponent₂_daggerTensor χ).μ_unitary
    (toComponent₂_daggerTensor χ).ε_unitary
    (fun f h => by
      have hn := (toComponent₂_map_eq_zero_iff χ _).mp h
      have h0 := Extension.ι₂_isNull_eq_zero χ.ext D₁ χ.char _ hn
      change (Extension.ι₂ χ.ext).map (R.G f) = 0
      rw [h0, Functor.map_zero])
    (χ.ext.codePoints₂ v hv) vac _ hvac

end Component

section Label

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (χ : K.ComponentDatum)

/-- **The opened projector at the vacuum label scales the strand unit** (Lemma 17.6): `√d ρ(e₀ ⊗ η) = (√d / √d') η`
when `√d' ρ(e₀ ⊗ η) = η`. -/
theorem vacuum_scaled (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
      F₁.homSpan .empty (.letter ())) (d d' : ℕ) (hv : VacuumReading (Kin := Kin) unit_mem d') :
    strandUnit Φ unit_mem ≫ (((Real.sqrt d : ℝ) : ℂ) • ((λ_ Φ.strandRange).inv ≫
        ((Functor.LaxMonoidal.ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) ▷ Φ.strandRange) ≫
          K.reader)) =
      ((((Real.sqrt d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹) • strandUnit Φ unit_mem := by
  rw [K.reader_real, Linear.comp_smul, ← comp_whiskerRight_assoc, K.point_real]
  erw [hv]
  rw [smul_smul]

/-- **The vacuum label is the label of the neutral grade, and the rank of the grades is `d'`** (Theorem 17.5,
Lemma 17.15 and Section 17): on a unit component with opened grades whose labels exhaust the points, when
`√d' ρ(e₀ ⊗ η) = η` for some positive `d'` and the strand is not
empty. The grade projector at the vacuum label scales `η` by `√d / √d'`, the neutral grade
projector fixes `η`, the grade projectors of distinct grades are orthogonal, and `η` is not zero. -/
theorem OpenedGrades.label_one_eq_vac (G : K.OpenedGrades χ) (hlabel : Function.Surjective G.label) {d' : ℕ}
    (hd' : 0 < d') (hv : VacuumReading (Kin := Kin) G.unit_mem d') (hn : 0 < F₁.dim ()) :
    G.label 1 = K.vac ∧ G.d = d' := by
  obtain ⟨g, hg⟩ := hlabel K.vac
  have h2 : ((Real.sqrt d' : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d' := Real.sqrt_pos.mpr (by exact_mod_cast hd')
    exact_mod_cast this.ne'
  have hc0 : (((Real.sqrt G.d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹ ≠ 0 := by
    have h1 : (0 : ℝ) < Real.sqrt G.d := Real.sqrt_pos.mpr (by exact_mod_cast G.d_pos)
    exact mul_ne_zero (by exact_mod_cast h1.ne') (inv_ne_zero h2)
  have hP : (G.grades.projection g).app ((toComponent χ).obj K.openedStrand) =
      K.inComponent χ (((Real.sqrt G.d : ℝ) : ℂ) • ((λ_ Φ.strandRange).inv ≫
        ((Functor.LaxMonoidal.ε (centralImage K.J) ≫ (centralImage K.J).map K.pointMap) ▷ Φ.strandRange) ≫
          K.reader)) := by
    rw [G.strand g, hg, K.openedProjector_vac G.d]
    rfl
  have hPg : K.inComponent χ (strandUnit Φ G.unit_mem) ≫
      (G.grades.projection g).app ((toComponent χ).obj K.openedStrand) =
      ((((Real.sqrt G.d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹) • K.inComponent χ (strandUnit Φ G.unit_mem) := by
    rw [hP, inComponent_comp (K := K) (χ := χ), K.vacuum_scaled G.unit_mem G.d d' hv, K.inComponent_smul χ]
  have hη0 : K.inComponent χ (strandUnit Φ G.unit_mem) ≠ 0 := by
    intro hη
    have hnorm : K.inComponent χ (strandUnit Φ G.unit_mem) ≫
        (K.componentDagger χ).adjoint (K.inComponent χ (strandUnit Φ G.unit_mem)) = (F₁.dim () : ℂ) • 𝟙 _ := by
      rw [K.inComponent_adjoint χ, inComponent_comp (K := K) (χ := χ), strandUnit_norm, K.inComponent_smul χ,
        inComponent_id (K := K) (χ := χ)]
    rw [hη, Limits.zero_comp] at hnorm
    have hd : (F₁.dim () : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    exact component_unit_ne_zero χ ((smul_eq_zero.mp hnorm.symm).resolve_left hd)
  have hg1 : g = 1 := by
    by_contra hne
    have h0 : ((((Real.sqrt G.d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹) •
        K.inComponent χ (strandUnit Φ G.unit_mem) = 0 := by
      rw [← hPg, ← G.unit_grade, Category.assoc, G.grades.orthogonal _ (Ne.symm hne), Limits.comp_zero]
    exact hη0 ((smul_eq_zero.mp h0).resolve_left hc0)
  subst hg1
  refine ⟨hg, ?_⟩
  have hc1 : ((((Real.sqrt G.d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹) •
      K.inComponent χ (strandUnit Φ G.unit_mem) = K.inComponent χ (strandUnit Φ G.unit_mem) :=
    hPg.symm.trans G.unit_grade
  have hc : (((Real.sqrt G.d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹ = 1 := by
    have h3 : ((((Real.sqrt G.d : ℝ) : ℂ)) * (((Real.sqrt d' : ℝ) : ℂ))⁻¹ - 1) •
        K.inComponent χ (strandUnit Φ G.unit_mem) = 0 := by
      rw [sub_smul, one_smul, hc1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hη0)
  have hs : Real.sqrt G.d = Real.sqrt d' := Complex.ofReal_injective ((mul_inv_eq_one₀ h2).mp hc)
  exact_mod_cast (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hs

end Label

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
